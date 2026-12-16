"""Floating literal spellings for tests/floatlit/run.sh: fixed edge cases
(ties, values next to ties, subnormals, the ends of the ranges, overflow)
and seeded random ones. Prints one spelling per line, without a suffix."""
import random
import sys

FIXED = [
    "0.0", "1.0", "0.1", "0.5", "3.14159265358979323846264338327950288",
    # binary32: 1 + 2^-24 is the midpoint of 1 and its successor (ties to
    # even give 1), and values just either side of it.
    "1.000000059604644775390625",
    "1.0000000596046447753906250000000000001",
    "1.0000000596046447753906249999999999999",
    # Through binary64 the value just above the binary32 midpoint becomes
    # the midpoint itself and would round to 1: a direct conversion gives
    # its successor.
    "1.00000005960464477539062501",
    "0x1.000001p0", "0x1.0000010000000001p0", "0x1.000000ffffffffffp0",
    # binary64: 2^53 + 1 is a midpoint; 2^53 + 3 rounds to even upwards.
    "9007199254740993.0", "9007199254740993.0000000001", "9007199254740992.9999999999",
    "9007199254740995.0",
    "0x1.00000000000008p0", "0x1.000000000000080000001p0", "0x1.00000000000017ffffp0",
    # Ends of the ranges and the subnormals.
    "3.4028234663852886e38", "3.4028235677973366e38", "3.4028235677973367e38",
    "1.17549435082228750797e-38", "1.4012984643248170709e-45", "7.0064923216240853546e-46",
    "7.0064923216240853547e-46", "1e-46",
    "1.7976931348623157e308", "1.7976931348623158e308", "1.797693134862315807937e308",
    "2.2250738585072014e-308", "2.2250738585072011e-308", "4.9406564584124654e-324",
    "2.4703282292062327e-324", "2.4703282292062328e-324", "1e-400", "1e400",
    "0x1p-1074", "0x1p-1075", "0x1.0000000000001p-1075", "0x1p-149", "0x1p-150",
    "0x1.000002p-150", "0x1.fffffffffffff8p1023", "0x1.fffffep127", "0x1.ffffffp127",
    "123456789012345678901234567890.0", "0.000000000000000000000000000000123456789",
    "1e23", "8.589973e9", "2.2250738585072012e-308", "6.92e-310", "1.0e-45",
    # x87 extended (the long double of x86_64-linux): 1 + 2^-64 is the
    # midpoint of 1 and its successor, 2^64 + 1 of two integers; the ends
    # of the range (LDBL_MAX, LDBL_MIN, LDBL_TRUE_MIN, half of it and just
    # above) and overflow.
    "1.0000000000000000000542101086242752217", "0x1.0000000000000001p0",
    "0x1.00000000000000010000001p0", "0x1.00000000000000030p0",
    "18446744073709551617.0", "18446744073709551619.0", "18446744073709551617.000000001",
    "1.18973149535723176502e4932", "1.18973149535723176508e4932", "1.1897314953572317651e4932",
    "3.36210314311209350626e-4932", "3.64519953188247460253e-4951", "1.82259976594123730126e-4951",
    "1.82259976594123730127e-4951", "1e-4952", "1e4933", "0x1p-16445", "0x1p-16446",
    "0x1.fffffffffffffffep16383", "0x1.ffffffffffffffffp16383",
]


def main() -> None:
    rnd = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
    out = list(FIXED)
    for _ in range(300):
        digits = "".join(rnd.choice("0123456789") for _ in range(rnd.randint(1, 30)))
        point = rnd.randint(0, len(digits))
        mant = (digits[:point] or "0") + "." + (digits[point:] or "0")
        out.append(f"{mant}e{rnd.randint(-340, 320)}")
    for _ in range(100):
        # The x87 exponent range.
        digits = "".join(rnd.choice("0123456789") for _ in range(rnd.randint(1, 25)))
        out.append(f"{digits[0]}.{digits[1:] or '0'}e{rnd.randint(-4960, 4940)}")
    for _ in range(150):
        frac = "".join(rnd.choice("0123456789abcdef") for _ in range(rnd.randint(1, 18)))
        out.append(f"0x{rnd.choice('123456789abcdef')}.{frac}p{rnd.randint(-1100, 1030)}")
    for _ in range(100):
        # Near binary32, binary64 and x87 midpoints: an exact midpoint in
        # decimal, nudged by one in the last place.
        prec = rnd.choice([24, 53, 64])
        m = rnd.getrandbits(prec) | (1 << (prec - 1))
        e = rnd.randint(-60, 60)
        num, den = (2 * m + 1) * 2 ** max(e, 0), 2 ** max(-e, 0) * 2
        # num / den exactly, as a decimal (den is a power of two).
        k = den.bit_length() - 1
        scaled = num * 5 ** k
        s = str(scaled).rjust(k + 1, "0")
        dec = s[: len(s) - k] + "." + (s[len(s) - k:] or "0")
        out.append(dec)
        out.append(dec + "1")
        out.append(dec[:-1] + str(int(dec[-1]) - 1) + "9" if dec[-1] != "0" else dec)
    print("\n".join(out))


main()
