import Teorema710CoprimalidadReforzadaC1
import Mathlib.Data.Int.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

/-!
# Logro Matemático #10 — Teorema #710 de MILO (`coprimalidad_reforzada_c1`) — Módulo Verificado

Contiene el Teorema #710 puro junto con cuatro motores estructurales y el Teorema Maestro
para las coprimalidades reforzadas en `c = 1` (Sección 8.31):

1. Motor 1 (`dualidad_divisibilidad_y_potencias_710`): dualidad exacta `M^2 ∣ (C0^2 + D0^2)`
   frente a `IsCoprime M (C0^2 - D0^2)`, coprimalidades simétricas `IsCoprime M C0` y `IsCoprime M D0`,
   y levantamiento cuadrático `IsCoprime ((C0 - D0)^2) ((C0 + D0)^2)`.
2. Motor 2 (`congruencia_mod8_y_separacion_2adica_710`): paridad de `C0 ± D0`, residuo
   `(C0^2 - D0^2) % 4 = 1`, refinamiento `(C0^2 - D0^2) % 8 = 1` bajo `4 ∣ D0`, y separación
   2-ádica en doblemente central (`Q % 4 = 1 ∧ S % 4 = 1 → (Q + S) % 4 = 2 ∧ ¬(4 ∣ Q + S)`).
3. Motor 3 (`necesidad_hipotesis_710`): contraejemplos formales de necesidad para la paridad
   opuesta de `(C0, D0)`, para `M % 2 = 1` y para `IsCoprime D 2`.
4. Motor 4 (`testigos_aritmeticos_consistencia_710`): testigos explícitos con identidades de
   Bézout sobre `(C0, D0, PQ, W) = (33, 56, 65, 1)` (`M ∈ {5, 13, 65}`) y `(Q, S) = (13, 5)`.
-/

namespace CuadradosMagicos3x3.Nivel3.Seccion8_31

/-- Motor 1: Dualidad `M^2 ∣ (C0^2 + D0^2)` frente a `IsCoprime M (C0^2 - D0^2)`,
    coprimalidades `IsCoprime M C0`, `IsCoprime M D0` y levantamiento cuadrático. -/
theorem dualidad_divisibilidad_y_potencias_710
    (M PQ W C0 D0 : ℤ)
    (hC0_odd : C0 % 2 = 1) (hD0_even : D0 % 2 = 0)
    (hcopCD : IsCoprime C0 D0)
    (hM_odd : M % 2 = 1) (hM_PQ : M ∣ PQ)
    (hDC_norm : D0 ^ 2 + C0 ^ 2 = W ^ 2 * PQ ^ 2) :
    M ^ 2 ∣ (C0 ^ 2 + D0 ^ 2) ∧
    IsCoprime M C0 ∧
    IsCoprime M D0 ∧
    IsCoprime ((C0 - D0) ^ 2) ((C0 + D0) ^ 2) ∧
    IsCoprime M ((C0 ^ 2 - D0 ^ 2) ^ 2) := by
  have h710 := coprimalidad_reforzada_c1 M PQ W C0 D0 hC0_odd hD0_even hcopCD hM_odd hM_PQ hDC_norm
  rcases hM_PQ with ⟨mPQ, hmPQ⟩
  have hM2_sum : M ^ 2 ∣ (C0 ^ 2 + D0 ^ 2) := by
    refine ⟨W ^ 2 * mPQ ^ 2, ?_⟩
    rw [hmPQ] at hDC_norm
    linarith [show W ^ 2 * (M * mPQ) ^ 2 = M ^ 2 * (W ^ 2 * mPQ ^ 2) by ring]
  have hcopMD0 : IsCoprime M D0 := by
    have hcopC2D0 : IsCoprime (C0 ^ 2) D0 := by rw [pow_two]; exact hcopCD.mul_left hcopCD
    rcases hcopC2D0 with ⟨a, b, hab⟩
    refine ⟨a * W ^ 2 * M * mPQ ^ 2, b - a * D0, ?_⟩
    have hC2 : C0 ^ 2 = W ^ 2 * (M * mPQ) ^ 2 - D0 ^ 2 := by rw [← hmPQ]; linarith only [hDC_norm]
    rw [← hab, hC2]; ring
  have hcopMC0 : IsCoprime M C0 := by
    have hcopD2C0 : IsCoprime (D0 ^ 2) C0 := by rw [pow_two]; exact hcopCD.symm.mul_left hcopCD.symm
    rcases hcopD2C0 with ⟨a, b, hab⟩
    refine ⟨a * W ^ 2 * M * mPQ ^ 2, b - a * C0, ?_⟩
    have hD2 : D0 ^ 2 = W ^ 2 * (M * mPQ) ^ 2 - C0 ^ 2 := by rw [← hmPQ]; linarith only [hDC_norm]
    rw [← hab, hD2]; ring
  have hcop_sq : IsCoprime ((C0 - D0) ^ 2) ((C0 + D0) ^ 2) := by
    have h1 : IsCoprime ((C0 - D0) ^ 2) (C0 + D0) := by
      rw [pow_two]; exact h710.1.mul_left h710.1
    have h2 : IsCoprime ((C0 - D0) ^ 2) ((C0 + D0) * (C0 + D0)) := h1.mul_right h1
    simpa [pow_two] using h2
  have hcop_Msq : IsCoprime M ((C0 ^ 2 - D0 ^ 2) ^ 2) := by
    rw [pow_two]; exact h710.2.1.mul_right h710.2.1
  exact ⟨hM2_sum, hcopMC0, hcopMD0, hcop_sq, hcop_Msq⟩

/-- Motor 2: Congruencias mod 4 y mod 8 para `C0^2 - D0^2` y separación 2-ádica en `Q ± S`. -/
theorem congruencia_mod8_y_separacion_2adica_710
    (C0 D0 Q S : ℤ) :
    (C0 % 2 = 1 → D0 % 2 = 0 →
      (C0 - D0) % 2 = 1 ∧ (C0 + D0) % 2 = 1 ∧ (C0 ^ 2 - D0 ^ 2) % 4 = 1) ∧
    (C0 % 2 = 1 → D0 % 4 = 0 → (C0 ^ 2 - D0 ^ 2) % 8 = 1) ∧
    (Q % 4 = 1 → S % 4 = 1 → (Q + S) % 4 = 2 ∧ ¬ ((4 : ℤ) ∣ Q + S) ∧ (4 : ℤ) ∣ Q - S) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hCo hDe
    set c : ℤ := C0 / 2; set d : ℤ := D0 / 2
    have hC : C0 = 2 * c + 1 := by omega
    have hD : D0 = 2 * d := by omega
    have hsq : C0 ^ 2 - D0 ^ 2 = 4 * (c ^ 2 + c - d ^ 2) + 1 := by rw [hC, hD]; ring
    exact ⟨by omega, by omega, by rw [hsq]; omega⟩
  · intro hCo hD4
    set c : ℤ := C0 / 2; set d : ℤ := D0 / 4
    have hC : C0 = 2 * c + 1 := by omega
    have hD : D0 = 4 * d := by omega
    have hparity : (c ^ 2 + c) % 2 = 0 := by
      have hcases : c % 2 = 0 ∨ c % 2 = 1 := by omega
      rcases hcases with h0 | h1
      · set k : ℤ := c / 2
        have hk : c = 2 * k := by omega
        rw [hk]; have : (2 * k) ^ 2 + 2 * k = 2 * (2 * k ^ 2 + k) := by ring
        rw [this]; omega
      · set k : ℤ := c / 2
        have hk : c = 2 * k + 1 := by omega
        rw [hk]; have : (2 * k + 1) ^ 2 + (2 * k + 1) = 2 * (2 * k ^ 2 + 3 * k + 1) := by ring
        rw [this]; omega
    set t : ℤ := (c ^ 2 + c) / 2
    have ht : c ^ 2 + c = 2 * t := by omega
    have hsq : C0 ^ 2 - D0 ^ 2 = 8 * (t - 2 * d ^ 2) + 1 := by
      rw [hC, hD]; linarith [show (2 * c + 1) ^ 2 - (4 * d) ^ 2 = 4 * (c ^ 2 + c) - 16 * d ^ 2 + 1 by ring]
    rw [hsq]; omega
  · intro hQ hS
    refine ⟨by omega, ?_, ?_⟩
    · rintro ⟨k, hk⟩; omega
    · exact ⟨(Q - S) / 4, by omega⟩

/-- Motor 3: Necesidad formal de las hipótesis de paridad de `(C0, D0)`, de `M % 2 = 1`
    y de `IsCoprime D 2` en doblemente central. -/
theorem necesidad_hipotesis_710 :
    (∃ C0 D0 : ℤ, IsCoprime C0 D0 ∧ ¬ IsCoprime (C0 - D0) (C0 + D0)) ∧
    (∃ M C0 D0 : ℤ, M = 2 ∧ C0 = 3 ∧ D0 = 1 ∧ M ∣ (C0 ^ 2 - D0 ^ 2) ∧ ¬ IsCoprime M (C0 ^ 2 - D0 ^ 2)) ∧
    (∃ D Q S : ℤ, ¬ IsUnit D ∧ IsCoprime Q S ∧ D ∣ Q - S ∧ D ∣ Q + S) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨3, 1, ⟨0, 1, by ring⟩, ?_⟩
    rintro ⟨u, v, huv⟩; omega
  · refine ⟨2, 3, 1, rfl, rfl, rfl, ⟨4, by ring⟩, ?_⟩
    rintro ⟨u, v, huv⟩; omega
  · refine ⟨2, 5, 3, ?_, ⟨-1, 2, by ring⟩, ⟨1, by ring⟩, ⟨4, by ring⟩⟩
    rintro ⟨u, hu⟩
    have h1 : (2 : ℤ) * (u.inv : ℤ) = 1 := by
      have := u.val_inv; rw [hu] at this; exact this
    omega

/-- Motor 4: Testigos aritméticos exactos con coeficientes de Bézout sobre
    `(C0, D0, PQ, W) = (33, 56, 65, 1)` (`M ∈ {5, 13, 65}`) y `(Q, S) = (13, 5)`. -/
theorem testigos_aritmeticos_consistencia_710 :
    ((33 : ℤ) ^ 2 + 56 ^ 2 = 1 ^ 2 * 65 ^ 2 ∧
      (-31 : ℤ) * (33 - 56) + (-8) * (33 + 56) = 1 ∧
      (63 : ℤ) * 65 + 2 * (33 ^ 2 - 56 ^ 2) = 1 ∧
      (315 : ℤ) * 13 + 2 * (33 ^ 2 - 56 ^ 2) = 1 ∧
      (819 : ℤ) * 5 + 2 * (33 ^ 2 - 56 ^ 2) = 1 ∧
      (33 ^ 2 - 56 ^ 2 : ℤ) % 8 = 1) ∧
    ((13 : ℤ) - 5 = 8 ∧ (13 : ℤ) + 5 = 18 ∧
      (2 : ℤ) * 13 + (-5) * 5 = 1 ∧ (13 + 5 : ℤ) % 4 = 2) := by
  decide

/-- Teorema Maestro del Logro #10 (Teorema #710): unifica las coprimalidades reforzadas,
    la dualidad `M^2 ∣ (C0^2 + D0^2)` vs `IsCoprime M (C0^2 - D0^2)` y la congruencia mod 8. -/
theorem teorema_710_maestro_coprimalidad_reforzada_c1
    (M PQ W C0 D0 : ℤ)
    (hC0_odd : C0 % 2 = 1) (hD0_even : D0 % 2 = 0)
    (hcopCD : IsCoprime C0 D0)
    (hM_odd : M % 2 = 1) (hM_PQ : M ∣ PQ)
    (hDC_norm : D0 ^ 2 + C0 ^ 2 = W ^ 2 * PQ ^ 2) :
    IsCoprime (C0 - D0) (C0 + D0) ∧
    IsCoprime M (C0 ^ 2 - D0 ^ 2) ∧
    M ^ 2 ∣ (C0 ^ 2 + D0 ^ 2) ∧
    (C0 ^ 2 - D0 ^ 2) % 4 = 1 ∧
    (D0 % 4 = 0 → (C0 ^ 2 - D0 ^ 2) % 8 = 1) ∧
    (∀ D Q S : ℤ, IsCoprime D (2 : ℤ) → ¬ IsUnit D → IsCoprime Q S → ¬ (D ∣ Q - S ∧ D ∣ Q + S)) := by
  have h710 := coprimalidad_reforzada_c1 M PQ W C0 D0 hC0_odd hD0_even hcopCD hM_odd hM_PQ hDC_norm
  have hm1 := dualidad_divisibilidad_y_potencias_710 M PQ W C0 D0 hC0_odd hD0_even hcopCD hM_odd hM_PQ hDC_norm
  have hm2 := congruencia_mod8_y_separacion_2adica_710 C0 D0 0 0
  exact ⟨h710.1, h710.2.1, hm1.1, (hm2.1 hC0_odd hD0_even).2.2, hm2.2.1 hC0_odd, h710.2.2.2.2⟩

#print axioms coprimalidad_reforzada_c1
#print axioms dualidad_divisibilidad_y_potencias_710
#print axioms congruencia_mod8_y_separacion_2adica_710
#print axioms necesidad_hipotesis_710
#print axioms testigos_aritmeticos_consistencia_710
#print axioms teorema_710_maestro_coprimalidad_reforzada_c1

end CuadradosMagicos3x3.Nivel3.Seccion8_31
