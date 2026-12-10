import Mathlib.Data.Int.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

/-!
# Teorema #710 del Índice Maestro de MILO — Extracto puro (`coprimalidad_reforzada_c1`)

Fuente exacta en el proyecto MILO:
`FORMAL_N3/AuditoriaSeccion8_31.lean`, líneas 220–280 (Sección 8.31).

Coprimalidades reforzadas en `c = 1`:
- En simplemente central: `IsCoprime (C0 - D0) (C0 + D0)` y `IsCoprime M (C0^2 - D0^2)`
  (implicando `IsCoprime M (C0 - D0)` y `IsCoprime M (C0 + D0)`) para todo divisor impar `M ∣ PQ`.
- En doblemente central: separación de `Q ± S` frente a todo divisor impar no unidad `D`.
-/

namespace CuadradosMagicos3x3.Nivel3.Seccion8_31

private lemma dvd_dos_a_y_dos_b_de_dif_y_suma_710
    (D a b : ℤ) (h_sub : D ∣ a - b) (h_add : D ∣ a + b) :
    (D ∣ 2 * a) ∧ (D ∣ 2 * b) := by
  rcases h_sub with ⟨u, hu⟩
  rcases h_add with ⟨v, hv⟩
  refine ⟨⟨u + v, by linarith⟩, ⟨v - u, by linarith⟩⟩

private lemma no_dvd_dif_y_suma_of_coprime_710
    (D a b : ℤ) (h_odd : IsCoprime D (2 : ℤ)) (h_nu : ¬ IsUnit D) (h_cop : IsCoprime a b) :
    ¬ (D ∣ a - b ∧ D ∣ a + b) := by
  rintro ⟨hsub, hadd⟩
  obtain ⟨h2a, h2b⟩ := dvd_dos_a_y_dos_b_de_dif_y_suma_710 D a b hsub hadd
  have ha : D ∣ a := h_odd.dvd_of_dvd_mul_left h2a
  have hb : D ∣ b := h_odd.dvd_of_dvd_mul_left h2b
  rcases h_cop with ⟨r, s, hrs⟩
  rcases ha with ⟨ka, hka⟩
  rcases hb with ⟨kb, hkb⟩
  exact h_nu (isUnit_of_dvd_one ⟨r * ka + s * kb, by rw [← hrs, hka, hkb]; ring⟩)

/-- Teorema #710 del Índice Maestro de MILO (`coprimalidad_reforzada_c1`). -/
theorem coprimalidad_reforzada_c1
    (M PQ W C0 D0 : ℤ)
    (hC0_odd : C0 % 2 = 1) (hD0_even : D0 % 2 = 0)
    (hcopCD : IsCoprime C0 D0)
    (hM_odd : M % 2 = 1) (hM_PQ : M ∣ PQ)
    (hDC_norm : D0 ^ 2 + C0 ^ 2 = W ^ 2 * PQ ^ 2) :
    IsCoprime (C0 - D0) (C0 + D0) ∧
    IsCoprime M (C0 ^ 2 - D0 ^ 2) ∧
    IsCoprime M (C0 - D0) ∧
    IsCoprime M (C0 + D0) ∧
    (∀ D Q S : ℤ, IsCoprime D (2 : ℤ) → ¬ IsUnit D → IsCoprime Q S → ¬ (D ∣ Q - S ∧ D ∣ Q + S)) := by
  have hcop_diff_sum : IsCoprime (C0 - D0) (C0 + D0) := by
    have hdiff_odd : (C0 - D0) % 2 = 1 := by omega
    have hcop_2 : IsCoprime (C0 - D0) 2 := ⟨1, -(C0 - D0 - 1) / 2, by omega⟩
    rcases hcopCD with ⟨a, b, hab⟩
    have h2comb : (a - b) * (C0 - D0) + (a + b) * (C0 + D0) = 2 := by
      calc (a - b) * (C0 - D0) + (a + b) * (C0 + D0) = 2 * (a * C0 + b * D0) := by ring
      _ = 2 := by rw [hab]; ring
    rcases hcop_2 with ⟨r, s, hrs⟩
    refine ⟨r + s * (a - b), s * (a + b), ?_⟩
    calc
      (r + s * (a - b)) * (C0 - D0) + s * (a + b) * (C0 + D0)
          = r * (C0 - D0) + s * ((a - b) * (C0 - D0) + (a + b) * (C0 + D0)) := by ring
      _ = r * (C0 - D0) + s * 2 := by rw [h2comb]
      _ = 1 := hrs
  rcases hM_PQ with ⟨mPQ, hmPQ⟩
  have hcopMD0 : IsCoprime M D0 := by
    have hcopC2D0 : IsCoprime (C0 ^ 2) D0 := by rw [pow_two]; exact hcopCD.mul_left hcopCD
    rcases hcopC2D0 with ⟨a, b, hab⟩
    refine ⟨a * W ^ 2 * M * mPQ ^ 2, b - a * D0, ?_⟩
    have hC2 : C0 ^ 2 = W ^ 2 * (M * mPQ) ^ 2 - D0 ^ 2 := by rw [← hmPQ]; linarith only [hDC_norm]
    rw [← hab, hC2]; ring
  have hcopM2 : IsCoprime M 2 := ⟨1, -(M - 1) / 2, by omega⟩
  have hcopM_2D02 : IsCoprime M (2 * D0 ^ 2) := by
    have hD2 : IsCoprime M (D0 ^ 2) := by rw [pow_two]; exact hcopMD0.mul_right hcopMD0
    exact hcopM2.mul_right hD2
  have hcopM_C2mD2 : IsCoprime M (C0 ^ 2 - D0 ^ 2) := by
    rcases hcopM_2D02 with ⟨a, b, hab⟩
    refine ⟨a + b * W ^ 2 * M * mPQ ^ 2, -b, ?_⟩
    have heq : C0 ^ 2 - D0 ^ 2 = W ^ 2 * (M * mPQ) ^ 2 - 2 * D0 ^ 2 := by
      rw [← hmPQ]; linarith only [hDC_norm]
    rw [heq]
    calc
      (a + b * W ^ 2 * M * mPQ ^ 2) * M + (-b) * (W ^ 2 * (M * mPQ) ^ 2 - 2 * D0 ^ 2)
          = a * M + b * (2 * D0 ^ 2) := by ring
      _ = 1 := hab
  have hcopM_minus : IsCoprime M (C0 - D0) := by
    rcases hcopM_C2mD2 with ⟨a, b, hab⟩
    refine ⟨a, b * (C0 + D0), ?_⟩
    have : C0 ^ 2 - D0 ^ 2 = (C0 + D0) * (C0 - D0) := by ring
    rw [this] at hab; linarith only [hab]
  have hcopM_plus : IsCoprime M (C0 + D0) := by
    rcases hcopM_C2mD2 with ⟨a, b, hab⟩
    refine ⟨a, b * (C0 - D0), ?_⟩
    have : C0 ^ 2 - D0 ^ 2 = (C0 - D0) * (C0 + D0) := by ring
    rw [this] at hab; linarith only [hab]
  refine ⟨hcop_diff_sum, hcopM_C2mD2, hcopM_minus, hcopM_plus, ?_⟩
  intro D Q S hodd hnu hcopQS
  exact no_dvd_dif_y_suma_of_coprime_710 D Q S hodd hnu hcopQS

#print axioms coprimalidad_reforzada_c1

end CuadradosMagicos3x3.Nivel3.Seccion8_31
