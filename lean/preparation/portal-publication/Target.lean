import Mathlib

def wishpool_target_prop : Prop :=
  ∀ q : ℕ, 3 < q →
    let m := q / 2
    let R := MvPolynomial (Fin m) ℂ
    let potential : Fin q → R := fun i =>
      if h : i.val < m then
        MvPolynomial.X ⟨i.val, h⟩
      else if hRev : q - 1 - i.val < m then
        -MvPolynomial.X ⟨q - 1 - i.val, hRev⟩
      else
        0
    let characteristic : (Fin q → R) → Polynomial R := fun values =>
      let shiftedMatrix : Matrix (Fin q) (Fin q) (Polynomial R) := fun i j =>
        if i = j then
          Polynomial.C (values i) - Polynomial.X
        else if (i.val + 1) % q = j.val ∨ (j.val + 1) % q = i.val then
          1
        else
          0
      shiftedMatrix.det
    let zeta := characteristic potential - characteristic (fun _ => 0)
    let generators : Fin m → R := fun i =>
      let k := i.val + 1
      (-1 : R) ^ (q + k) * zeta.coeff (q - 2 * k)
    let spectralIdeal : Ideal R := Ideal.span (Set.range generators)
    let coordinatePolynomials : Fin m → R := fun i => MvPolynomial.X i
    let originIdeal : Ideal R := Ideal.span (Set.range coordinatePolynomials)
    ∃ threshold : ℕ, ∀ exponent : ℕ, threshold ≤ exponent →
      Module.finrank ℂ (Ideal.Quotient (spectralIdeal ⊔ originIdeal ^ exponent)) = 2 ^ m
