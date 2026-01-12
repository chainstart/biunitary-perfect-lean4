# Bi-unitary Perfect Numbers in Lean 4

This project formalizes the theory of bi-unitary divisors and bi-unitary perfect numbers in Lean 4, with Wall's complete characterization theorem as the centerpiece.

## Project Overview

This project **focuses on bi-unitary divisor theory**, with additional results on structural constraints:

### Main Content: Bi-unitary Theory ⭐
1. **Bi-unitary Divisors**: Definition and basic properties
2. **σ** Function**: Bi-unitary divisor sum function and its multiplicativity
3. **Wall's Theorem (1972)**: Complete characterization - only 6, 60, and 90 are bi-unitary perfect

### Additional Content: Structural Constraints
1. **Goto's Theorem (2007)**: Upper bounds on unitary perfect numbers
2. **Frei's Theorem (1978)**: Constraints when not divisible by 3

## File Structure

```
mathlib-contrib/
├── lakefile.lean
└── Mathlib/
    └── NumberTheory/
        ├── UnitaryDivisor.lean              # Base definitions (from previous work)
        ├── UnitaryPerfect.lean              # Unitary perfect numbers
        ├── BiunitaryDivisor.lean            # ⭐ Bi-unitary divisor theory (158 lines)
        ├── BiunitaryPerfect.lean            # ⭐ Wall's theorem (66 lines)
        └── UnitaryPerfect/
            └── StructuralConstraints.lean   # Goto & Frei theorems (190 lines)
```

## Code Statistics

- **Total Lines**: 414 lines of new code
  - **Bi-unitary theory**: 224 lines (54%) ⭐
  - **Structural constraints**: 190 lines (46%)
- **Sorry Placeholders**: 21 (for complex proofs to be completed)
- **Axioms**: 4 (Frei's theorem × 3 + Wall's theorem × 1)

## Main Results

### BiunitaryDivisor.lean ⭐
The core of this project - bi-unitary divisor theory:

- **`gcuDivisor` (gcd*)**: Greatest common unitary divisor
  ```lean
  def gcuDivisor (a b : ℕ) : ℕ :=
    if h : ((unitaryDivisors a) ∩ (unitaryDivisors b)).Nonempty
    then ((unitaryDivisors a) ∩ (unitaryDivisors b)).sup' h id
    else 1
  ```

- **`BiunitaryDivisor`**: A divisor d of n is bi-unitary if it's unitary and gcd*(d, n/d) = 1
  ```lean
  def BiunitaryDivisor (d n : ℕ) : Prop :=
    UnitaryDivisor d n ∧ gcd* d (n / d) = 1
  ```

- **`biunitaryDivisorSum` (σ**)**: Sum of bi-unitary divisors
- **`biunitaryDivisorSum_mul`**: Multiplicativity for coprime arguments

### BiunitaryPerfect.lean ⭐
Wall's complete characterization:

- **`BiunitaryPerfect`**: n is bi-unitary perfect if σ**(n) = 2n
- **Computational verification**:
  - `six_biunitary_perfect`: σ**(6) = 12 ✓
  - `sixty_biunitary_perfect`: σ**(60) = 120 ✓
  - `ninety_biunitary_perfect`: σ**(90) = 180 ✓
- **`wall_theorem`**: ∀ n, BiunitaryPerfect n → n = 6 ∨ n = 60 ∨ n = 90 (axiom)

### StructuralConstraints.lean
Supporting results on unitary perfect numbers:

- `goto_bound`: If m is unitary perfect with ω(m) prime factors, then m < 2^(2^ω(m))
- `frei_2_144_divisibility`: 2^144 | m when 3 ∤ m (axiom)
- `frei_odd_prime_count`: ≥144 odd prime factors when 3 ∤ m (axiom)
- `frei_magnitude`: m > 10^440 when 3 ∤ m (axiom)

## Build Instructions

```bash
cd mathlib-contrib
lake build
```

Current status: ✅ **All files compile successfully!**

## Mathematical Background

### Bi-unitary Divisors
A divisor d of n is **bi-unitary** if:
1. d is a unitary divisor of n (gcd(d, n/d) = 1)
2. gcd*(d, n/d) = 1, where gcd* is the greatest common *unitary* divisor

This is stronger than being merely unitary.

### Bi-unitary Perfect Numbers
A number n is **bi-unitary perfect** if σ**(n) = 2n.

**Wall's Theorem (1972)**: There are exactly **three** bi-unitary perfect numbers:
- 6 = 2 × 3
- 60 = 2² × 3 × 5
- 90 = 2 × 3² × 5

This contrasts sharply with:
- Infinitely many unitary perfect numbers (conjectured)
- 51 known classical perfect numbers (as of 2024)

## References

### Primary Sources (Bi-unitary Theory)
- **Wall, C. R. (1972)**. "Bi-Unitary Perfect Numbers." *Proceedings of the American Mathematical Society*, 33, 39-42.
- **Suryanarayana, D. (1972)**. "The number of bi-unitary divisors of an integer." *Lecture Notes in Mathematics*, 251.

### Additional Results (Structural Constraints)
- Goto, T. (2007). "Upper Bounds for Unitary Perfect Numbers and Unitary Harmonic Numbers." *Rocky Mountain Journal of Mathematics*, 37(5), 1557-1576.
- Frei, H. A. M. (1978). "Über unitar perfekte Zahlen." *Elemente der Mathematik*, 33, 95-96.

## Related Projects

- **Unitary Perfect Numbers**: `/home/biostar/work/math/unitary-perfect-lean4/` - Foundation theory of unitary divisors and unitary perfect numbers

## Current Status

- ✅ Framework complete
- ✅ All definitions implemented
- ✅ Compiles successfully
- ⏳ 21 proof placeholders (sorry) to be completed
  - **High priority**: bi-unitary theory proofs
  - **Medium priority**: structural constraint proofs
- ⏳ Wall's theorem: computational verification done, exhaustive proof axiomatized
- ⏳ Linting and documentation refinement pending

## Future Work

### High Priority
1. Complete proofs for bi-unitary divisor properties (gcd*, BiunitaryDivisor)
2. Prove multiplicativity of σ** rigorously
3. Attempt partial formalization of Wall's theorem

### Medium Priority
1. Complete Goto's theorem proof
2. Explore Frei's theorem formalization feasibility

### Low Priority
1. Full formalization of Wall's 28-case exhaustive proof (long-term project)
2. Additional properties of bi-unitary divisors

---

**Date**: 2026-01-11
**Lean Version**: 4.26.0
**Mathlib Version**: 4.26.0
**Focus**: Bi-unitary Perfect Numbers & Wall's Theorem
