# HAKC for Orange Pi

[HAKC](https://github.com/mit-ll/HAKC) (Hardware-Assisted Kernel Compartmentalization — PAC + MTE)
ported to the **Orange Pi 6 Plus (CIX Phecda board)** on the **6.6-cix** kernel.

This is a working port: the instrumented kernel boots fully and runs the
network stack (WiFi, IPv4, IPv6 incl. SLAAC/RA autoconfig, Tailscale, HTTPS)
with PMCPass instrumentation active (thousands of live `check_hakc_data_access`
calls).

## Layout

```
HAKC-for-orangepi/
├── PMC-Pass/        LLVM pass plugin that emits HAKC sign/auth/transfer instrumentation
└── linux-orangepi/  submodule -> haohao-brian/linux-orangepi @ orange-pi-6.6-cix
                     (the 6.6-cix kernel with HAKC runtime + boundary fixes)
```

```sh
git clone --recurse-submodules https://github.com/haohao-brian/HAKC-for-orangepi.git
```

## Build

### 1. PMCPass plugin

```sh
cd PMC-Pass && cmake -S . -B build && cmake --build build
# -> build/lib/PMCPass.so
```
Built against LLVM/clang 14.

### 2. Kernel

> [!IMPORTANT]
> **`-flegacy-pass-manager` is mandatory.** clang 14 defaults to the new pass
> manager, but PMCPass only registers with the legacy PM
> (`RegisterStandardPasses`, no `llvmGetPassPluginInfo`). Without this flag the
> plugin loads but **never runs** — you get a kernel with zero HAKC
> instrumentation and no error. `-march` must include `+memtag+pauth` or the
> `xpaci`/`pacia`/`ldg` inline asm fails to assemble.

```sh
cd linux-orangepi
PASS=$(realpath ../PMC-Pass/build/lib/PMCPass.so)
make -j"$(nproc)" Image modules LLVM=1 LLVM_IAS=1 \
    KCFLAGS="-fplugin=$PASS -flegacy-pass-manager -march=armv8.5-a+memtag+pauth"
```

Verify the pass actually ran:
```sh
llvm-objdump -dr net/ipv6/ipv6.ko | grep -c check_hakc_data_access   # should be thousands, not 0
```

### 3. Deploy (Orange Pi 6 Plus)

The bootloader reads the kernel from the FAT ESP partition (`IMAGE-mte`), **not**
`/boot/*`. The ESP device name can change across reboots (sda1/sdb1) — find the
~200 MB partition with `lsblk`.

```sh
sudo mount /dev/sda1 /mnt/esp           # adjust device per lsblk
sudo cp arch/arm64/boot/Image /mnt/esp/IMAGE-mte
sudo cp net/ipv6/ipv6.ko /lib/modules/6.6.89-cix-mte+/kernel/net/ipv6/ipv6.ko
sudo sync && sudo umount /mnt/esp
```
WiFi modules (mac80211/cfg80211/rtl8xxxu) and ipv6.ko load from rootfs
`/lib/modules/6.6.89-cix-mte+/`, not initramfs.

## Status & known limitations

- **Works:** full boot, WiFi, IPv4/IPv6 (incl. RA autoconfig), Tailscale, HTTPS,
  IPv4/IPv6 ping — all under active PMCPass instrumentation.
- **Single compartment:** only `net/ipv6/` is instrumented (one clique,
  RED, access mask SILVER|GREEN). The rest of the kernel is the trusted base.
  This is **not** the paper's multi-compartment mutual distrust — there is no
  second compartment (e.g. nf_tables) to be isolated from.
- **Advisory enforcement:** `check_hakc_access` logs `HAKC ENFORCE DENY` on auth
  mismatch but strips and returns the pointer rather than killing the access.
- **Boundary strips vs. transfers:** where ipv6-clique pointers cross into
  uninstrumented core (e.g. `neigh->ops`, `sk_prot`, `dst->output`), the fix
  strips the PAC bits at the consumer rather than doing a proper clique transfer.
  This is required because Orange Pi is VA_BITS=48 (the upstream HAKC target was
  VA_BITS=39, where signed kernel pointers stay canonical and uninstrumented code
  can dereference them directly). The cleaner fix is to extend PMCPass to skip
  signing static address-of-symbol stores on all paths (StoreInst/PHI/Call), so
  shared structures are never clique-bound in the first place.

## Hardware

CIX Phecda board (Orange Pi 6 Plus), ARM64 with FEAT_PAuth + FEAT_FPAC + FEAT_MTE.
