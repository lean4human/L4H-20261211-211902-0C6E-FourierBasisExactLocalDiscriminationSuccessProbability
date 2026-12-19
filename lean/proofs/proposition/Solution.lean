import Mathlib
import Target

open Matrix

private noncomputable def frobSq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, Complex.normSq (M i j)

private lemma frobSq_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ frobSq M := by
  unfold frobSq
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

private lemma frobSq_one (n : ℕ) : frobSq (1 : Matrix (Fin n) (Fin n) ℂ) = (n : ℝ) := by
  unfold frobSq
  have hrow : ∀ i : Fin n, (∑ j : Fin n, Complex.normSq ((1 : Matrix (Fin n) (Fin n) ℂ) i j)) = 1 := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp [Matrix.one_apply_eq]
    · intro j _ hji
      simp [Matrix.one_apply_ne (Ne.symm hji)]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  simp [hrow]

private lemma frobSq_eq_trace_re {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    (frobSq M : ℂ) = ∑ j : Fin n, (M.conjTranspose * M) j j := by
  unfold frobSq
  push_cast
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Matrix.conjTranspose_apply, Complex.conj_mul', Complex.normSq_eq_norm_sq]

private lemma sum_frobSq_mul {n m : ℕ} (K : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (hK : ∑ a : Fin m, (K a).conjTranspose * K a = 1) (M : Matrix (Fin n) (Fin n) ℂ) :
    ∑ a : Fin m, frobSq (K a * M) = frobSq M := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [frobSq_eq_trace_re]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hmat :
      ∑ a : Fin m, (K a * M).conjTranspose * (K a * M) = M.conjTranspose * M := by
    calc
      ∑ a : Fin m, (K a * M).conjTranspose * (K a * M)
          = ∑ a : Fin m, M.conjTranspose * (((K a).conjTranspose * K a) * M) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = M.conjTranspose * ∑ a : Fin m, ((K a).conjTranspose * K a) * M := by
            rw [← Matrix.mul_sum]
      _ = M.conjTranspose * ((∑ a : Fin m, (K a).conjTranspose * K a) * M) := by
            rw [← Matrix.sum_mul]
      _ = M.conjTranspose * M := by
            rw [hK, Matrix.one_mul]
  have hentry := congrArg (fun X : Matrix (Fin n) (Fin n) ℂ => X j j) hmat
  simpa [Matrix.sum_apply] using hentry

private lemma actA_actB_comm {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (v : Fin n × Fin n → ℂ) :
    fourierLDOIActB B (fourierLDOIActA A v) = fourierLDOIActA A (fourierLDOIActB B v) := by
  funext p
  unfold fourierLDOIActA fourierLDOIActB
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

private lemma actA_mul {n : ℕ} (K A : Matrix (Fin n) (Fin n) ℂ) (v : Fin n × Fin n → ℂ) :
    fourierLDOIActA K (fourierLDOIActA A v) = fourierLDOIActA (K * A) v := by
  funext p
  unfold fourierLDOIActA
  simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

private lemma actB_mul {n : ℕ} (K B : Matrix (Fin n) (Fin n) ℂ) (v : Fin n × Fin n → ℂ) :
    fourierLDOIActB K (fourierLDOIActB B v) = fourierLDOIActB (K * B) v := by
  funext p
  unfold fourierLDOIActB
  simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

private lemma actA_one {n : ℕ} (v : Fin n × Fin n → ℂ) :
    fourierLDOIActA (1 : Matrix (Fin n) (Fin n) ℂ) v = v := by
  funext p
  unfold fourierLDOIActA
  rw [Finset.sum_eq_single p.1]
  · simp [Matrix.one_apply_eq]
  · intro a _ ha
    simp [Matrix.one_apply_ne (Ne.symm ha)]
  · intro hp
    exact (hp (Finset.mem_univ p.1)).elim

private lemma actB_one {n : ℕ} (v : Fin n × Fin n → ℂ) :
    fourierLDOIActB (1 : Matrix (Fin n) (Fin n) ℂ) v = v := by
  funext p
  unfold fourierLDOIActB
  rw [Finset.sum_eq_single p.2]
  · simp [Matrix.one_apply_eq]
  · intro b _ hb
    simp [Matrix.one_apply_ne (Ne.symm hb)]
  · intro hp
    exact (hp (Finset.mem_univ p.2)).elim

private lemma actA_actB_apply {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (v : Fin n × Fin n → ℂ)
    (p : Fin n × Fin n) :
    fourierLDOIActA A (fourierLDOIActB B v) p =
      ∑ a : Fin n, ∑ b : Fin n, A p.1 a * B p.2 b * v (a, b) := by
  unfold fourierLDOIActA fourierLDOIActB
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

private lemma normSq_sum_mul_le {ι : Type*} (s : Finset ι) (f g : ι → ℂ) :
    Complex.normSq (∑ i ∈ s, f i * g i) ≤
      (∑ i ∈ s, Complex.normSq (f i)) * (∑ i ∈ s, Complex.normSq (g i)) := by
  rw [Complex.normSq_eq_norm_sq]
  have h2 : ‖∑ i ∈ s, f i * g i‖ ≤ ∑ i ∈ s, ‖f i‖ * ‖g i‖ := by
    calc
      ‖∑ i ∈ s, f i * g i‖ ≤ ∑ i ∈ s, ‖f i * g i‖ := norm_sum_le s _
      _ = ∑ i ∈ s, ‖f i‖ * ‖g i‖ := by simp
  have h3 : ‖∑ i ∈ s, f i * g i‖ ^ 2 ≤ (∑ i ∈ s, ‖f i‖ * ‖g i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h2 2
  have h4 : (∑ i ∈ s, ‖f i‖ * ‖g i‖) ^ 2 ≤ (∑ i ∈ s, ‖f i‖ ^ 2) * (∑ i ∈ s, ‖g i‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq s (fun i => ‖f i‖) (fun i => ‖g i‖)
  have h5 : (∑ i ∈ s, ‖f i‖ ^ 2) = ∑ i ∈ s, Complex.normSq (f i) := by
    simp [Complex.normSq_eq_norm_sq]
  have h6 : (∑ i ∈ s, ‖g i‖ ^ 2) = ∑ i ∈ s, Complex.normSq (g i) := by
    simp [Complex.normSq_eq_norm_sq]
  rw [← h5, ← h6]
  exact le_trans h3 h4

private lemma normSq_add_mul_le (x1 x2 y1 y2 : ℂ) :
    Complex.normSq (x1 * y1 + x2 * y2) ≤
      (Complex.normSq x1 + Complex.normSq x2) * (Complex.normSq y1 + Complex.normSq y2) := by
  have h := Complex.normSq_nonneg (x1 * star y2 - x2 * star y1)
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im] at h ⊢
  nlinarith

private lemma normSq_fourierLDOIEntry {n : ℕ} (i k : Fin n) :
    Complex.normSq (fourierLDOIEntry n i k) = 1 / (n : ℝ) := by
  unfold fourierLDOIEntry
  rw [map_div₀]
  have hexp : Complex.normSq (Complex.exp (2 * Real.pi * Complex.I * (i.val : ℂ) * (k.val : ℂ) / (n : ℂ))) = 1 := by
    rw [Complex.normSq_eq_norm_sq]
    have hre : (2 * Real.pi * Complex.I * (i.val : ℂ) * (k.val : ℂ) / (n : ℂ)).re = 0 := by
      have hcast :
          2 * Real.pi * Complex.I * (i.val : ℂ) * (k.val : ℂ) / (n : ℂ) =
            (((2 * Real.pi * (i.val : ℝ) * (k.val : ℝ) / (n : ℝ)) : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [hcast]
      simp
    rw [Complex.norm_exp, hre, Real.exp_zero, one_pow]
  rw [hexp, Complex.normSq_ofReal]
  have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg n)
  rw [hsq]

private lemma mass_state_le {n : ℕ} (hn : 3 ≤ n) (g : Fin n × Fin n)
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    fourierLDOIMass (fourierLDOIActA A (fourierLDOIActB B (fourierLDOIState g))) ≤
      (1 / 2 : ℝ) * frobSq A * frobSq B := by
  by_cases h1 : g.1 = g.2
  · have hpt : ∀ p : Fin n × Fin n,
        Complex.normSq (fourierLDOIActA A (fourierLDOIActB B (fourierLDOIState g)) p) ≤
          (1 / (n : ℝ)) * (∑ a : Fin n, Complex.normSq (A p.1 a)) *
            (∑ b : Fin n, Complex.normSq (B p.2 b)) := by
      intro p
      rw [actA_actB_apply]
      have hval :
          ∑ a : Fin n, ∑ b : Fin n, A p.1 a * B p.2 b * fourierLDOIState g (a, b) =
            ∑ a : Fin n, (A p.1 a * fourierLDOIEntry n g.1 a) * B p.2 a := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single a]
        · simp [fourierLDOIState, h1]
          ring
        · intro b _ hba
          simp [fourierLDOIState, h1, Ne.symm hba]
        · intro ha
          exact (ha (Finset.mem_univ a)).elim
      rw [hval]
      have hcs := normSq_sum_mul_le Finset.univ
        (fun a => A p.1 a * fourierLDOIEntry n g.1 a) (fun a => B p.2 a)
      have hleft :
          ∑ a : Fin n, Complex.normSq (A p.1 a * fourierLDOIEntry n g.1 a) =
            (1 / (n : ℝ)) * ∑ a : Fin n, Complex.normSq (A p.1 a) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_mul, normSq_fourierLDOIEntry, mul_comm]
      rw [hleft] at hcs
      linarith
    unfold fourierLDOIMass
    calc
      ∑ p : Fin n × Fin n, Complex.normSq (fourierLDOIActA A (fourierLDOIActB B (fourierLDOIState g)) p)
          ≤ ∑ p : Fin n × Fin n,
              (1 / (n : ℝ)) * (∑ a : Fin n, Complex.normSq (A p.1 a)) *
                (∑ b : Fin n, Complex.normSq (B p.2 b)) :=
            Finset.sum_le_sum fun p _ => hpt p
      _ = (1 / (n : ℝ)) * frobSq A * frobSq B := by
            unfold frobSq
            rw [Fintype.sum_prod_type]
            simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ (1 / 2 : ℝ) * frobSq A * frobSq B := by
            have hinv : (1 / (n : ℝ)) ≤ (1 / 2 : ℝ) := by
              have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
              exact one_div_le_one_div_of_le (by norm_num) h2n
            have hAB : 0 ≤ frobSq A * frobSq B := mul_nonneg (frobSq_nonneg A) (frobSq_nonneg B)
            nlinarith
  · have hpair_le : ∀ (M : Matrix (Fin n) (Fin n) ℂ) (r : Fin n),
        Complex.normSq (M r g.1) + Complex.normSq (M r g.2) ≤
          ∑ a : Fin n, Complex.normSq (M r a) := by
      intro M r
      have hsub : ({g.1, g.2} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      have hsum : ∑ a ∈ ({g.1, g.2} : Finset (Fin n)), Complex.normSq (M r a) =
          Complex.normSq (M r g.1) + Complex.normSq (M r g.2) := by
        rw [Finset.sum_pair h1]
      rw [← hsum]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Complex.normSq_nonneg _
    have hpt : ∀ p : Fin n × Fin n,
        Complex.normSq (fourierLDOIActA A (fourierLDOIActB B (fourierLDOIState g)) p) ≤
          (1 / 2 : ℝ) * (∑ a : Fin n, Complex.normSq (A p.1 a)) *
            (∑ b : Fin n, Complex.normSq (B p.2 b)) := by
      intro p
      rw [actA_actB_apply]
      have hsqrt2 : Complex.normSq ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
        rw [Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num)]
      have hsum_single : ∀ (u v : Fin n),
          ∑ a : Fin n, ∑ b : Fin n, A p.1 a * B p.2 b *
            (Pi.single (u, v) (1 : ℂ) : Fin n × Fin n → ℂ) (a, b) = A p.1 u * B p.2 v := by
        intro u v
        rw [Finset.sum_eq_single u]
        · rw [Finset.sum_eq_single v]
          · simp
          · intro b _ hbv
            have hne : (u, b) ≠ (u, v) := fun h => hbv (Prod.mk.inj h).2
            simp [Pi.single_eq_of_ne hne]
          · intro hv
            exact (hv (Finset.mem_univ v)).elim
        · intro a _ hau
          refine Finset.sum_eq_zero fun b _ => ?_
          have hne : (a, b) ≠ (u, v) := fun h => hau (Prod.mk.inj h).1
          simp [Pi.single_eq_of_ne hne]
        · intro hu
          exact (hu (Finset.mem_univ u)).elim
      by_cases h2 : g.1 < g.2
      · have hval :
            ∑ a : Fin n, ∑ b : Fin n, A p.1 a * B p.2 b * fourierLDOIState g (a, b) =
              (A p.1 g.1 * B p.2 g.2 + A p.1 g.2 * B p.2 g.1) / (Real.sqrt 2 : ℂ) := by
          have hrewrite :
              ∑ a : Fin n, ∑ b : Fin n, A p.1 a * B p.2 b * fourierLDOIState g (a, b) =
                ((∑ a : Fin n, ∑ b : Fin n, A p.1 a * B p.2 b *
                    (Pi.single (g.1, g.2) (1 : ℂ) : Fin n × Fin n → ℂ) (a, b)) +
                  (∑ a : Fin n, ∑ b : Fin n, A p.1 a * B p.2 b *
                    (Pi.single (g.2, g.1) (1 : ℂ) : Fin n × Fin n → ℂ) (a, b))) /
                  (Real.sqrt 2 : ℂ) := by
            simp only [fourierLDOIState, h1, ↓reduceIte, h2]
            rw [← Finset.sum_add_distrib, Finset.sum_div]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Finset.sum_add_distrib, Finset.sum_div]
            refine Finset.sum_congr rfl fun b _ => ?_
            ring
          rw [hrewrite, hsum_single, hsum_single]
        rw [hval, map_div₀, hsqrt2]
        have hcs := normSq_add_mul_le (A p.1 g.1) (A p.1 g.2) (B p.2 g.2) (B p.2 g.1)
        have hA := hpair_le A p.1
        have hB := hpair_le B p.2
        have hA0 : 0 ≤ Complex.normSq (A p.1 g.1) + Complex.normSq (A p.1 g.2) :=
          add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
        have hB0 : 0 ≤ ∑ b : Fin n, Complex.normSq (B p.2 b) :=
          Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
        nlinarith
      · have hval :
            ∑ a : Fin n, ∑ b : Fin n, A p.1 a * B p.2 b * fourierLDOIState g (a, b) =
              (A p.1 g.2 * B p.2 g.1 + A p.1 g.1 * (-B p.2 g.2)) / (Real.sqrt 2 : ℂ) := by
          have hrewrite :
              ∑ a : Fin n, ∑ b : Fin n, A p.1 a * B p.2 b * fourierLDOIState g (a, b) =
                ((∑ a : Fin n, ∑ b : Fin n, A p.1 a * B p.2 b *
                    (Pi.single (g.2, g.1) (1 : ℂ) : Fin n × Fin n → ℂ) (a, b)) -
                  (∑ a : Fin n, ∑ b : Fin n, A p.1 a * B p.2 b *
                    (Pi.single (g.1, g.2) (1 : ℂ) : Fin n × Fin n → ℂ) (a, b))) /
                  (Real.sqrt 2 : ℂ) := by
            simp only [fourierLDOIState, h1, ↓reduceIte, h2]
            rw [← Finset.sum_sub_distrib, Finset.sum_div]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Finset.sum_sub_distrib, Finset.sum_div]
            refine Finset.sum_congr rfl fun b _ => ?_
            ring
          rw [hrewrite, hsum_single, hsum_single]
          ring
        rw [hval, map_div₀, hsqrt2]
        have hcs := normSq_add_mul_le (A p.1 g.2) (A p.1 g.1) (B p.2 g.1) (-B p.2 g.2)
        rw [Complex.normSq_neg] at hcs
        have hA := hpair_le A p.1
        have hB := hpair_le B p.2
        have hA0 : 0 ≤ Complex.normSq (A p.1 g.1) + Complex.normSq (A p.1 g.2) :=
          add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
        have hB0 : 0 ≤ ∑ b : Fin n, Complex.normSq (B p.2 b) :=
          Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
        nlinarith
    unfold fourierLDOIMass
    calc
      ∑ p : Fin n × Fin n, Complex.normSq (fourierLDOIActA A (fourierLDOIActB B (fourierLDOIState g)) p)
          ≤ ∑ p : Fin n × Fin n,
              (1 / 2 : ℝ) * (∑ a : Fin n, Complex.normSq (A p.1 a)) *
                (∑ b : Fin n, Complex.normSq (B p.2 b)) :=
            Finset.sum_le_sum fun p _ => hpt p
      _ = (1 / 2 : ℝ) * frobSq A * frobSq B := by
            unfold frobSq
            rw [Fintype.sum_prod_type]
            simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]

private lemma protocol_score_le {n : ℕ} (hn : 3 ≤ n) (T : FourierLDOIProtocol n) :
    ∀ (A B : Matrix (Fin n) (Fin n) ℂ),
      ∑ l : Fin n × Fin n,
        fourierLDOIScore l T (fourierLDOIActA A (fourierLDOIActB B (fourierLDOIState l))) ≤
        (1 / 2 : ℝ) * frobSq A * frobSq B := by
  induction T with
  | leaf g =>
    intro A B
    simp only [fourierLDOIScore]
    rw [Finset.sum_eq_single g]
    · simp only [↓reduceIte]
      exact mass_state_le hn g A B
    · intro l _ hlg
      simp [Ne.symm hlg]
    · intro hg
      exact (hg (Finset.mem_univ g)).elim
  | alice K complete next ih =>
    intro A B
    simp only [fourierLDOIScore]
    rw [Finset.sum_comm]
    calc
      ∑ a, ∑ l : Fin n × Fin n,
          fourierLDOIScore l (next a)
            (fourierLDOIActA (K a) (fourierLDOIActA A (fourierLDOIActB B (fourierLDOIState l))))
          = ∑ a, ∑ l : Fin n × Fin n,
              fourierLDOIScore l (next a)
                (fourierLDOIActA (K a * A) (fourierLDOIActB B (fourierLDOIState l))) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
            rw [actA_mul]
      _ ≤ ∑ a, (1 / 2 : ℝ) * frobSq (K a * A) * frobSq B :=
            Finset.sum_le_sum fun a _ => ih a (K a * A) B
      _ = (1 / 2 : ℝ) * (∑ a, frobSq (K a * A)) * frobSq B := by
            rw [Finset.mul_sum, Finset.sum_mul]
      _ = (1 / 2 : ℝ) * frobSq A * frobSq B := by
            rw [sum_frobSq_mul K complete A]
  | bob K complete next ih =>
    intro A B
    simp only [fourierLDOIScore]
    rw [Finset.sum_comm]
    calc
      ∑ a, ∑ l : Fin n × Fin n,
          fourierLDOIScore l (next a)
            (fourierLDOIActB (K a) (fourierLDOIActA A (fourierLDOIActB B (fourierLDOIState l))))
          = ∑ a, ∑ l : Fin n × Fin n,
              fourierLDOIScore l (next a)
                (fourierLDOIActA A (fourierLDOIActB (K a * B) (fourierLDOIState l))) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
            rw [actA_actB_comm, actB_mul]
      _ ≤ ∑ a, (1 / 2 : ℝ) * frobSq A * frobSq (K a * B) :=
            Finset.sum_le_sum fun a _ => ih a A (K a * B)
      _ = (1 / 2 : ℝ) * frobSq A * (∑ a, frobSq (K a * B)) := by
            rw [Finset.mul_sum]
      _ = (1 / 2 : ℝ) * frobSq A * frobSq B := by
            rw [sum_frobSq_mul K complete B]

private lemma fourierLDOISuccess_le_half {n : ℕ} (hn : 3 ≤ n) (T : FourierLDOIProtocol n) :
    fourierLDOISuccess n T ≤ (1 / 2 : ℝ) := by
  unfold fourierLDOISuccess
  have hbound := protocol_score_le hn T 1 1
  simp only [actA_one, actB_one, frobSq_one] at hbound
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnsq_pos : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos hn_pos
  have hmul : (1 / (n : ℝ) ^ 2) * ∑ l, fourierLDOIScore l T (fourierLDOIState l) ≤
      (1 / (n : ℝ) ^ 2) * ((1 / 2 : ℝ) * (n : ℝ) * (n : ℝ)) :=
    mul_le_mul_of_nonneg_left hbound (by positivity)
  have hrhs : (1 / (n : ℝ) ^ 2) * ((1 / 2 : ℝ) * (n : ℝ) * (n : ℝ)) = (1 / 2 : ℝ) := by
    field_simp
  linarith

private def cycNext {n : ℕ} (hn : 3 ≤ n) (k : Fin n) : Fin n :=
  ⟨(k.val + 1) % n, Nat.mod_lt _ (by omega)⟩

private def cycPrev {n : ℕ} (hn : 3 ≤ n) (k : Fin n) : Fin n :=
  ⟨(k.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩

private lemma cycNext_ne {n : ℕ} (hn : 3 ≤ n) (k : Fin n) : cycNext hn k ≠ k := by
  intro h
  have hv : (k.val + 1) % n = k.val := congrArg Fin.val h
  have hk : k.val < n := k.isLt
  by_cases hlt : k.val + 1 < n
  · rw [Nat.mod_eq_of_lt hlt] at hv
    omega
  · have heq : k.val + 1 = n := by omega
    rw [heq, Nat.mod_self] at hv
    omega

private lemma cycPrev_cycNext {n : ℕ} (hn : 3 ≤ n) (k : Fin n) :
    cycPrev hn (cycNext hn k) = k := by
  apply Fin.ext
  change ((k.val + 1) % n + n - 1) % n = k.val
  have hk : k.val < n := k.isLt
  by_cases hlt : k.val + 1 < n
  · rw [Nat.mod_eq_of_lt hlt]
    have h1 : k.val + 1 + n - 1 = k.val + n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  · have heq : k.val + 1 = n := by omega
    rw [heq, Nat.mod_self]
    have h1 : 0 + n - 1 = k.val := by omega
    rw [h1, Nat.mod_eq_of_lt hk]

private lemma cycNext_cycPrev {n : ℕ} (hn : 3 ≤ n) (k : Fin n) :
    cycNext hn (cycPrev hn k) = k := by
  apply Fin.ext
  change ((k.val + n - 1) % n + 1) % n = k.val
  have hk : k.val < n := k.isLt
  by_cases h0 : k.val = 0
  · rw [h0]
    have hlt1 : 0 + n - 1 < n := by omega
    rw [Nat.mod_eq_of_lt hlt1]
    have h2 : 0 + n - 1 + 1 = n := by omega
    rw [h2, Nat.mod_self]
  · have h1 : k.val + n - 1 = (k.val - 1) + n := by omega
    have hlt1 : k.val - 1 < n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt1]
    have h2 : k.val - 1 + 1 = k.val := by omega
    rw [h2, Nat.mod_eq_of_lt hk]

private noncomputable def round1Kraus {n : ℕ} (hn : 3 ≤ n) (k : Fin n) :
    Matrix (Fin n) (Fin n) ℂ :=
  fun r c => if r = c ∧ (r = k ∨ r = cycNext hn k) then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0

private lemma round1Kraus_complete {n : ℕ} (hn : 3 ≤ n) :
    ∑ k : Fin n, (round1Kraus hn k).conjTranspose * round1Kraus hn k = 1 := by
  ext i j
  rw [Matrix.sum_apply]
  have hterm : ∀ k : Fin n,
      ((round1Kraus hn k).conjTranspose * round1Kraus hn k) i j =
        if i = j ∧ (i = k ∨ i = cycNext hn k) then ((1 / 2 : ℝ) : ℂ) else 0 := by
    intro k
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single i]
    · simp only [Matrix.conjTranspose_apply, round1Kraus]
      by_cases hij : i = j
      · subst hij
        by_cases hki : i = k ∨ i = cycNext hn k
        · simp only [true_and, hki, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
          norm_cast
          have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
          field_simp
          linarith
        · simp [hki]
      · simp [hij]
    · intro r _ hri
      simp [Matrix.conjTranspose_apply, round1Kraus, hri]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  simp_rw [hterm]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.one_apply_eq]
    have hne : i ≠ cycPrev hn i := by
      intro heq
      have h1 := congrArg (cycNext hn) heq
      rw [cycNext_cycPrev] at h1
      exact cycNext_ne hn i h1
    have hiff : ∀ k : Fin n, (i = k ∨ i = cycNext hn k) ↔ (k = i ∨ k = cycPrev hn i) := by
      intro k
      constructor
      · rintro (rfl | h)
        · exact Or.inl rfl
        · right
          rw [h, cycPrev_cycNext]
      · rintro (rfl | rfl)
        · exact Or.inl rfl
        · right
          rw [cycNext_cycPrev]
    simp only [true_and, hiff]
    rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun k : Fin n => k = i ∨ k = cycPrev hn i) = {i, cycPrev hn i} := by
      ext k
      simp
    rw [hfilt, Finset.sum_pair hne]
    norm_num
  · rw [Matrix.one_apply_ne hij]
    simp [hij]

private noncomputable def rowMat {n : ℕ} (hn : 3 ≤ n) (u : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  fun r c => if r = ⟨0, by omega⟩ then (u c : ℂ) else 0

private lemma rowMat_complete {n : ℕ} (hn : 3 ≤ n) (u : Fin n → Fin n → ℝ)
    (hu : ∀ i j : Fin n, ∑ a : Fin n, u a i * u a j = if i = j then 1 else 0) :
    ∑ a : Fin n, (rowMat hn (u a)).conjTranspose * rowMat hn (u a) = 1 := by
  ext i j
  rw [Matrix.sum_apply]
  have hterm : ∀ a : Fin n,
      ((rowMat hn (u a)).conjTranspose * rowMat hn (u a)) i j = ((u a i * u a j : ℝ) : ℂ) := by
    intro a
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin n)]
    · simp [Matrix.conjTranspose_apply, rowMat]
    · intro r _ hr
      simp [Matrix.conjTranspose_apply, rowMat, hr]
    · intro h0
      exact (h0 (Finset.mem_univ _)).elim
  simp_rw [hterm]
  rw [← Complex.ofReal_sum, hu i j]
  by_cases hij : i = j
  · subst hij
    simp [Matrix.one_apply_eq]
  · simp [Matrix.one_apply_ne hij, hij]

private noncomputable def pairBasis {n : ℕ} (k j : Fin n) (a c : Fin n) : ℝ :=
  if a = k then
    if c = k ∨ c = j then 1 / Real.sqrt 2 else 0
  else if a = j then
    if c = k then 1 / Real.sqrt 2 else if c = j then -(1 / Real.sqrt 2) else 0
  else
    if c = a then 1 else 0

private lemma pairBasis_ortho {n : ℕ} {k j : Fin n} (hkj : k ≠ j) (i m : Fin n) :
    ∑ a : Fin n, pairBasis k j a i * pairBasis k j a m = if i = m then 1 else 0 := by
  have hsplit :
      ∑ a : Fin n, pairBasis k j a i * pairBasis k j a m =
        pairBasis k j k i * pairBasis k j k m +
        pairBasis k j j i * pairBasis k j j m +
        ∑ a ∈ Finset.univ.filter (fun a => a ≠ k ∧ a ≠ j),
          pairBasis k j a i * pairBasis k j a m := by
    have hdisj : Disjoint ({k, j} : Finset (Fin n)) (Finset.univ.filter (fun a => a ≠ k ∧ a ≠ j)) := by
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
        true_and] at ha1 ha2
      rcases ha1 with rfl | rfl
      · exact ha2.1 rfl
      · exact ha2.2 rfl
    have hunion : ({k, j} : Finset (Fin n)) ∪ Finset.univ.filter (fun a => a ≠ k ∧ a ≠ j) = Finset.univ := by
      ext a
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
        Finset.mem_univ, true_and, iff_true]
      by_cases h1 : a = k
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : a = j
        · exact Or.inl (Or.inr h2)
        · exact Or.inr ⟨h1, h2⟩
    conv_lhs => rw [← hunion]
    rw [Finset.sum_union hdisj, Finset.sum_pair hkj]
  rw [hsplit]
  have hrest :
      ∑ a ∈ Finset.univ.filter (fun a => a ≠ k ∧ a ≠ j),
          pairBasis k j a i * pairBasis k j a m =
        if i = m ∧ i ≠ k ∧ i ≠ j then 1 else 0 := by
    by_cases hi : i ≠ k ∧ i ≠ j
    · rw [Finset.sum_eq_single i]
      · simp [pairBasis, hi.1, hi.2, eq_comm]
      · intro a ha hai
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        simp [pairBasis, ha.1, ha.2, Ne.symm hai]
      · intro hnot
        exfalso
        apply hnot
        simp [hi.1, hi.2]
    · have hzero : ∀ a ∈ Finset.univ.filter (fun a => a ≠ k ∧ a ≠ j),
          pairBasis k j a i * pairBasis k j a m = 0 := by
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        have hia : i ≠ a := by
          intro h
          subst h
          exact hi ha
        simp [pairBasis, ha.1, ha.2, hia]
      rw [Finset.sum_eq_zero hzero]
      have hfalse : ¬(i = m ∧ i ≠ k ∧ i ≠ j) := fun h => hi h.2
      simp [hfalse]
  rw [hrest]
  have hsq : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp
    linarith
  by_cases hi1 : i = k
  · rw [hi1]
    by_cases hm1 : m = k
    · rw [hm1]
      simp only [pairBasis, ↓reduceIte, true_or, hkj.symm, ne_eq, not_true_eq_false, false_and,
        and_false, add_zero]
      linarith
    · by_cases hm2 : m = j
      · rw [hm2]
        simp only [pairBasis, ↓reduceIte, true_or, or_true, hkj.symm, hkj, ne_eq, not_true_eq_false,
          false_and, and_false, add_zero]
        ring
      · simp [pairBasis, hkj.symm, hm1, hm2, Ne.symm hm1]
  · by_cases hi2 : i = j
    · rw [hi2]
      by_cases hm1 : m = k
      · rw [hm1]
        simp only [pairBasis, ↓reduceIte, or_true, true_or, hkj.symm, hkj, ne_eq, not_true_eq_false,
          and_false, add_zero]
        ring
      · by_cases hm2 : m = j
        · rw [hm2]
          simp only [pairBasis, ↓reduceIte, or_true, hkj.symm, ne_eq, not_true_eq_false, and_false,
            add_zero]
          linarith
        · simp [pairBasis, hkj.symm, hm1, hm2, Ne.symm hm2]
    · by_cases him : i = m
      · rw [him]
        have hm1 : m ≠ k := by rwa [← him]
        have hm2 : m ≠ j := by rwa [← him]
        simp [pairBasis, hm1, hm2]
      · simp [pairBasis, hi1, hi2, him]

private def compBasis {n : ℕ} (a c : Fin n) : ℝ :=
  if c = a then 1 else 0

private lemma compBasis_ortho {n : ℕ} (i m : Fin n) :
    ∑ a : Fin n, compBasis a i * compBasis a m = if i = m then 1 else 0 := by
  rw [Finset.sum_eq_single i]
  · simp [compBasis, eq_comm]
  · intro a _ hai
    simp [compBasis, Ne.symm hai]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

private def symPair {n : ℕ} (u v : Fin n) : Fin n × Fin n :=
  if u < v then (u, v) else (v, u)

private def antiPair {n : ℕ} (u v : Fin n) : Fin n × Fin n :=
  if u < v then (v, u) else (u, v)

private noncomputable def optProtocol (n : ℕ) (hn : 3 ≤ n) : FourierLDOIProtocol n :=
  .alice (round1Kraus hn) (round1Kraus_complete hn) fun k =>
    let j := cycNext hn k
    let hkj : k ≠ j := (cycNext_ne hn k).symm
    .bob (fun b => rowMat hn (pairBasis k j b)) (rowMat_complete hn (pairBasis k j) (pairBasis_ortho hkj)) fun b =>
      if b = k ∨ b = j then
        .alice (fun a => rowMat hn (pairBasis k j a))
          (rowMat_complete hn (pairBasis k j) (pairBasis_ortho hkj)) fun a =>
          if a = b then .leaf (symPair k j) else .leaf (antiPair k j)
      else
        .alice (fun a => rowMat hn (compBasis a))
          (rowMat_complete hn compBasis compBasis_ortho) fun a =>
          .leaf (symPair a b)

private lemma mass_rowMat_rowMat {n : ℕ} (hn : 3 ≤ n) (u w : Fin n → ℝ) (v : Fin n × Fin n → ℂ) :
    fourierLDOIMass (fourierLDOIActA (rowMat hn u) (fourierLDOIActB (rowMat hn w) v)) =
      Complex.normSq (∑ a : Fin n, ∑ b : Fin n, (u a : ℂ) * (w b : ℂ) * v (a, b)) := by
  unfold fourierLDOIMass
  let z0 : Fin n := ⟨0, by omega⟩
  rw [Finset.sum_eq_single (z0, z0)]
  · rw [actA_actB_apply]
    simp [rowMat, z0]
  · intro p _ hp
    rw [actA_actB_apply]
    have hne : p.1 ≠ z0 ∨ p.2 ≠ z0 := by
      by_contra h
      push Not at h
      exact hp (Prod.ext h.1 h.2)
    have hzero : ∑ a : Fin n, ∑ b : Fin n, rowMat hn u p.1 a * rowMat hn w p.2 b * v (a, b) = 0 := by
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      rcases hne with h1 | h2
      · simp [rowMat, z0, h1]
      · simp [rowMat, z0, h2]
    rw [hzero, map_zero]
  · intro hz
    exact (hz (Finset.mem_univ _)).elim

private lemma actA_round1Kraus_apply {n : ℕ} (hn : 3 ≤ n) (k : Fin n) (v : Fin n × Fin n → ℂ)
    (p : Fin n × Fin n) :
    fourierLDOIActA (round1Kraus hn k) v p =
      if p.1 = k ∨ p.1 = cycNext hn k then ((1 / Real.sqrt 2 : ℝ) : ℂ) * v p else 0 := by
  unfold fourierLDOIActA
  rw [Finset.sum_eq_single p.1]
  · simp [round1Kraus]
  · intro a _ hap
    simp [round1Kraus, Ne.symm hap]
  · intro hp
    exact (hp (Finset.mem_univ _)).elim

private lemma state_symPair {n : ℕ} {u v : Fin n} (huv : u ≠ v) (p : Fin n × Fin n) :
    fourierLDOIState (symPair u v) p =
      if p = (u, v) ∨ p = (v, u) then (1 / (Real.sqrt 2 : ℂ)) else 0 := by
  by_cases hlt : u < v
  · have hsp : symPair u v = (u, v) := by simp [symPair, hlt]
    rw [hsp]
    have hneq : (u, v) ≠ (v, u) := fun h => huv (Prod.mk.inj h).1
    simp only [fourierLDOIState, huv, ↓reduceIte, hlt]
    by_cases hp1 : p = (u, v)
    · rw [hp1]
      simp [Pi.single_eq_of_ne hneq]
    · by_cases hp2 : p = (v, u)
      · rw [hp2]
        simp [Pi.single_eq_of_ne hneq.symm]
      · simp [hp1, hp2]
  · have hsp : symPair u v = (v, u) := by simp [symPair, hlt]
    rw [hsp]
    have hlt' : v < u := lt_of_le_of_ne (le_of_not_gt hlt) huv.symm
    have hneq : (v, u) ≠ (u, v) := fun h => huv.symm (Prod.mk.inj h).1
    simp only [fourierLDOIState, huv.symm, ↓reduceIte, hlt']
    by_cases hp1 : p = (v, u)
    · rw [hp1]
      simp [Pi.single_eq_of_ne hneq]
    · by_cases hp2 : p = (u, v)
      · rw [hp2]
        simp [Pi.single_eq_of_ne hneq.symm]
      · simp [hp1, hp2]

private lemma state_antiPair {n : ℕ} {u v : Fin n} (huv : u ≠ v) (p : Fin n × Fin n) :
    fourierLDOIState (antiPair u v) p =
      if u < v then
        if p = (u, v) then (1 / (Real.sqrt 2 : ℂ))
        else if p = (v, u) then -(1 / (Real.sqrt 2 : ℂ))
        else 0
      else
        if p = (v, u) then (1 / (Real.sqrt 2 : ℂ))
        else if p = (u, v) then -(1 / (Real.sqrt 2 : ℂ))
        else 0 := by
  by_cases hlt : u < v
  · have hanti : antiPair u v = (v, u) := by simp [antiPair, hlt]
    rw [hanti]
    have h1 : ¬(v = u) := huv.symm
    have h2 : ¬(v < u) := not_lt_of_gt hlt
    have hneq : (u, v) ≠ (v, u) := fun h => huv (Prod.mk.inj h).1
    simp only [fourierLDOIState, h1, ↓reduceIte, h2, hlt]
    by_cases hp1 : p = (u, v)
    · rw [hp1]
      simp [Pi.single_eq_of_ne hneq]
    · by_cases hp2 : p = (v, u)
      · rw [hp2]
        simp [h1]; ring
      · simp [hp1, hp2]
  · have hanti : antiPair u v = (u, v) := by simp [antiPair, hlt]
    rw [hanti]
    have h1 : ¬(u = v) := huv
    have h2 : ¬(u < v) := hlt
    have hneq : (v, u) ≠ (u, v) := fun h => huv.symm (Prod.mk.inj h).1
    simp only [fourierLDOIState, h1, ↓reduceIte, h2]
    by_cases hp1 : p = (v, u)
    · rw [hp1]
      simp [Pi.single_eq_of_ne hneq]
    · by_cases hp2 : p = (u, v)
      · rw [hp2]
        simp [h1]; ring
      · simp [hp1, hp2]

private lemma sum_two_points {n : ℕ} {u v : Fin n} (huv : u ≠ v) (f : Fin n × Fin n → ℂ)
    (hf : ∀ p : Fin n × Fin n, p ≠ (u, v) → p ≠ (v, u) → f p = 0) :
    ∑ a : Fin n, ∑ b : Fin n, f (a, b) = f (u, v) + f (v, u) := by
  rw [← Fintype.sum_prod_type]
  have hneq : (u, v) ≠ (v, u) := fun h => huv (Prod.mk.inj h).1
  rw [← Finset.sum_subset (Finset.subset_univ ({(u, v), (v, u)} : Finset (Fin n × Fin n)))]
  · rw [Finset.sum_pair hneq]
  · intro p _ hp
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    exact hf p hp.1 hp.2

private lemma normSq_inv_sqrt2_quartic (s : ℂ) (hs : s = 1 / 2 ∨ s = -(1 / 2)) :
    Complex.normSq s = (1 / 4 : ℝ) := by
  rcases hs with rfl | rfl <;> norm_num [Complex.normSq_apply]

private lemma optProtocol_success (n : ℕ) (hn : 3 ≤ n) :
    fourierLDOISuccess n (optProtocol n hn) = (1 / 2 : ℝ) := by
  unfold fourierLDOISuccess
  have hsqrt2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    norm_cast
    exact Real.mul_self_sqrt (by norm_num)
  have hsqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    norm_cast
    exact Real.sqrt_ne_zero'.mpr (by norm_num)
  have hpow4 : (Real.sqrt 2 : ℂ) ^ 4 = 4 := by
    calc
      (Real.sqrt 2 : ℂ) ^ 4 = ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) *
          ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) := by ring
      _ = 2 * 2 := by rw [hsqrt2]
      _ = 4 := by norm_num
  have hscore_sum :
      ∑ l : Fin n × Fin n, fourierLDOIScore l (optProtocol n hn) (fourierLDOIState l) =
        ((n : ℝ) ^ 2) * (1 / 2 : ℝ) := by
    unfold optProtocol
    simp only [fourierLDOIScore]
    rw [Finset.sum_comm]
    have hk_val : ∀ k : Fin n,
        ∑ l : Fin n × Fin n,
          ∑ b : Fin n,
            fourierLDOIScore l
              (if b = k ∨ b = cycNext hn k then
                FourierLDOIProtocol.alice (fun a => rowMat hn (pairBasis k (cycNext hn k) a))
                  (rowMat_complete hn (pairBasis k (cycNext hn k))
                    (pairBasis_ortho (cycNext_ne hn k).symm))
                  fun a =>
                    if a = b then .leaf (symPair k (cycNext hn k))
                    else .leaf (antiPair k (cycNext hn k))
              else
                FourierLDOIProtocol.alice (fun a => rowMat hn (compBasis a))
                  (rowMat_complete hn compBasis compBasis_ortho) fun a => .leaf (symPair a b))
              (fourierLDOIActB (rowMat hn (pairBasis k (cycNext hn k) b))
                (fourierLDOIActA (round1Kraus hn k) (fourierLDOIState l))) =
        (n : ℝ) * (1 / 2 : ℝ) := by
      intro k
      set j := cycNext hn k with hj_def
      have hkj : k ≠ j := (cycNext_ne hn k).symm
      rw [Finset.sum_comm]
      have hb_val : ∀ b : Fin n,
          ∑ l : Fin n × Fin n,
            fourierLDOIScore l
              (if b = k ∨ b = j then
                FourierLDOIProtocol.alice (fun a => rowMat hn (pairBasis k j a))
                  (rowMat_complete hn (pairBasis k j) (pairBasis_ortho hkj)) fun a =>
                    if a = b then .leaf (symPair k j) else .leaf (antiPair k j)
              else
                FourierLDOIProtocol.alice (fun a => rowMat hn (compBasis a))
                  (rowMat_complete hn compBasis compBasis_ortho) fun a => .leaf (symPair a b))
              (fourierLDOIActB (rowMat hn (pairBasis k j b))
                (fourierLDOIActA (round1Kraus hn k) (fourierLDOIState l))) = (1 / 2 : ℝ) := by
        intro b
        by_cases hbkj : b = k ∨ b = j
        · simp only [hbkj, ↓reduceIte, fourierLDOIScore]
          rw [Finset.sum_comm]
          have hleaf : ∀ a : Fin n,
              ∑ l : Fin n × Fin n,
                fourierLDOIScore l
                  (if a = b then .leaf (symPair k j) else .leaf (antiPair k j))
                  (fourierLDOIActA (rowMat hn (pairBasis k j a))
                    (fourierLDOIActB (rowMat hn (pairBasis k j b))
                      (fourierLDOIActA (round1Kraus hn k) (fourierLDOIState l)))) =
              if a = k ∨ a = j then (1 / 4 : ℝ) else 0 := by
            intro a
            have hcollapse : ∀ g : Fin n × Fin n,
                ∑ l : Fin n × Fin n,
                  fourierLDOIScore l (.leaf g)
                    (fourierLDOIActA (rowMat hn (pairBasis k j a))
                      (fourierLDOIActB (rowMat hn (pairBasis k j b))
                        (fourierLDOIActA (round1Kraus hn k) (fourierLDOIState l)))) =
                Complex.normSq
                  (∑ x : Fin n, ∑ y : Fin n,
                    (pairBasis k j a x : ℂ) * (pairBasis k j b y : ℂ) *
                      fourierLDOIActA (round1Kraus hn k) (fourierLDOIState g) (x, y)) := by
              intro g
              simp only [fourierLDOIScore]
              rw [Finset.sum_eq_single g]
              · simp only [↓reduceIte]
                exact mass_rowMat_rowMat hn (pairBasis k j a) (pairBasis k j b) _
              · intro l _ hlg
                simp [Ne.symm hlg]
              · intro hg
                exact (hg (Finset.mem_univ g)).elim
            by_cases hab : a = b
            · rw [hab] at hcollapse
              simp only [hab, ↓reduceIte]
              rw [hcollapse (symPair k j)]
              have ha_kj : b = k ∨ b = j := hbkj
              simp only [ha_kj, ↓reduceIte]
              have hsum2 :
                  ∑ x : Fin n, ∑ y : Fin n,
                    (pairBasis k j b x : ℂ) * (pairBasis k j b y : ℂ) *
                      fourierLDOIActA (round1Kraus hn k) (fourierLDOIState (symPair k j)) (x, y) =
                  (pairBasis k j b k : ℂ) * (pairBasis k j b j : ℂ) *
                      fourierLDOIActA (round1Kraus hn k) (fourierLDOIState (symPair k j)) (k, j) +
                  (pairBasis k j b j : ℂ) * (pairBasis k j b k : ℂ) *
                      fourierLDOIActA (round1Kraus hn k) (fourierLDOIState (symPair k j)) (j, k) := by
                exact sum_two_points hkj
                  (fun p => (pairBasis k j b p.1 : ℂ) * (pairBasis k j b p.2 : ℂ) *
                    fourierLDOIActA (round1Kraus hn k) (fourierLDOIState (symPair k j)) p)
                  (fun p hp1 hp2 => by
                    rw [actA_round1Kraus_apply, state_symPair hkj]
                    simp [hp1, hp2])
              rw [hsum2, actA_round1Kraus_apply, actA_round1Kraus_apply,
                state_symPair hkj, state_symPair hkj]
              simp only [← hj_def, true_or, or_true, ↓reduceIte]
              apply normSq_inv_sqrt2_quartic
              rcases hbkj with hb_eq | hb_eq
              · left
                rw [hb_eq]
                simp only [pairBasis, ↓reduceIte, true_or, or_true]
                push_cast
                field_simp [hsqrt2_ne]
                rw [hpow4]
                ring
              · right
                rw [hb_eq]
                simp only [pairBasis, hkj.symm, ↓reduceIte]
                push_cast
                field_simp [hsqrt2_ne]
                rw [hpow4]
                ring
            · simp only [hab, ↓reduceIte]
              rw [hcollapse (antiPair k j)]
              by_cases hakj : a = k ∨ a = j
              · simp only [hakj, ↓reduceIte]
                have hsum2 :
                    ∑ x : Fin n, ∑ y : Fin n,
                      (pairBasis k j a x : ℂ) * (pairBasis k j b y : ℂ) *
                        fourierLDOIActA (round1Kraus hn k) (fourierLDOIState (antiPair k j)) (x, y) =
                    (pairBasis k j a k : ℂ) * (pairBasis k j b j : ℂ) *
                        fourierLDOIActA (round1Kraus hn k) (fourierLDOIState (antiPair k j)) (k, j) +
                    (pairBasis k j a j : ℂ) * (pairBasis k j b k : ℂ) *
                        fourierLDOIActA (round1Kraus hn k) (fourierLDOIState (antiPair k j)) (j, k) := by
                  exact sum_two_points hkj
                    (fun p => (pairBasis k j a p.1 : ℂ) * (pairBasis k j b p.2 : ℂ) *
                      fourierLDOIActA (round1Kraus hn k) (fourierLDOIState (antiPair k j)) p)
                    (fun p hp1 hp2 => by
                      rw [actA_round1Kraus_apply, state_antiPair hkj]
                      split_ifs <;> simp)
                rw [hsum2, actA_round1Kraus_apply, actA_round1Kraus_apply,
                  state_antiPair hkj, state_antiPair hkj]
                simp only [← hj_def, true_or, or_true, ↓reduceIte]
                have hneq_kj : (k, j) ≠ (j, k) := fun h => hkj (Prod.mk.inj h).1
                have hneq_jk : (j, k) ≠ (k, j) := hneq_kj.symm
                have hcase_ab : (a = k ∧ b = j) ∨ (a = j ∧ b = k) := by
                  rcases hakj with ha_eq | ha_eq <;> rcases hbkj with hb_eq | hb_eq
                  · exact (hab (ha_eq.trans hb_eq.symm)).elim
                  · exact Or.inl ⟨ha_eq, hb_eq⟩
                  · exact Or.inr ⟨ha_eq, hb_eq⟩
                  · exact (hab (ha_eq.trans hb_eq.symm)).elim
                apply normSq_inv_sqrt2_quartic
                rcases hcase_ab with ⟨ha_eq, hb_eq⟩ | ⟨ha_eq, hb_eq⟩
                · rw [ha_eq, hb_eq]
                  by_cases hlt : k < j
                  · right
                    simp only [hlt, ↓reduceIte, hneq_jk, pairBasis, true_or, or_true, hkj.symm]
                    push_cast
                    field_simp [hsqrt2_ne]
                    rw [hpow4]
                    ring
                  · left
                    simp only [hlt, ↓reduceIte, hneq_kj, pairBasis, true_or, or_true, hkj.symm]
                    push_cast
                    field_simp [hsqrt2_ne]
                    rw [hpow4]
                    ring
                · rw [ha_eq, hb_eq]
                  by_cases hlt : k < j
                  · left
                    simp only [hlt, ↓reduceIte, hneq_jk, pairBasis, true_or, or_true, hkj.symm]
                    push_cast
                    field_simp [hsqrt2_ne]
                    rw [hpow4]
                    ring
                  · right
                    simp only [hlt, ↓reduceIte, hneq_kj, pairBasis, true_or, or_true, hkj.symm]
                    push_cast
                    field_simp [hsqrt2_ne]
                    rw [hpow4]
                    ring
              · simp only [hakj, ↓reduceIte]
                push Not at hakj
                have hzero :
                    ∑ x : Fin n, ∑ y : Fin n,
                      (pairBasis k j a x : ℂ) * (pairBasis k j b y : ℂ) *
                        fourierLDOIActA (round1Kraus hn k) (fourierLDOIState (antiPair k j)) (x, y) = 0 := by
                  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
                  rw [actA_round1Kraus_apply]
                  rw [← hj_def]
                  by_cases hx : x = k ∨ x = j
                  · have hxa : x ≠ a := by
                      rcases hx with rfl | rfl
                      · exact hakj.1.symm
                      · exact hakj.2.symm
                    simp [pairBasis, hakj.1, hakj.2, hxa]
                  · simp [hx]
                rw [hzero, map_zero]
          simp_rw [hleaf]
          rw [← Finset.sum_filter]
          have hfilt : Finset.univ.filter (fun a : Fin n => a = k ∨ a = j) = {k, j} := by
            ext a
            simp
          rw [hfilt, Finset.sum_pair hkj]
          norm_num
        · simp only [hbkj, ↓reduceIte, fourierLDOIScore]
          push Not at hbkj
          rw [Finset.sum_comm]
          have hleaf : ∀ a : Fin n,
              ∑ l : Fin n × Fin n,
                (if symPair a b = l then
                  fourierLDOIMass
                    (fourierLDOIActA (rowMat hn (compBasis a))
                      (fourierLDOIActB (rowMat hn (pairBasis k j b))
                        (fourierLDOIActA (round1Kraus hn k) (fourierLDOIState l))))
                else 0) =
              if a = k ∨ a = j then (1 / 4 : ℝ) else 0 := by
            intro a
            rw [Finset.sum_eq_single (symPair a b)]
            · simp only [↓reduceIte]
              rw [mass_rowMat_rowMat]
              have hsum1 :
                  ∑ x : Fin n, ∑ y : Fin n,
                    (compBasis a x : ℂ) * (pairBasis k j b y : ℂ) *
                      fourierLDOIActA (round1Kraus hn k) (fourierLDOIState (symPair a b)) (x, y) =
                  fourierLDOIActA (round1Kraus hn k) (fourierLDOIState (symPair a b)) (a, b) := by
                rw [Finset.sum_eq_single a]
                · rw [Finset.sum_eq_single b]
                  · simp [compBasis, pairBasis, hbkj.1, hbkj.2]
                  · intro y _ hyb
                    simp [pairBasis, hbkj.1, hbkj.2, hyb]
                  · intro hb
                    exact (hb (Finset.mem_univ b)).elim
                · intro x _ hxa
                  refine Finset.sum_eq_zero fun y _ => ?_
                  simp [compBasis, hxa]
                · intro ha
                  exact (ha (Finset.mem_univ a)).elim
              rw [hsum1, actA_round1Kraus_apply, ← hj_def]
              by_cases hakj : a = k ∨ a = j
              · have hab : a ≠ b := by
                  rcases hakj with rfl | rfl
                  · exact hbkj.1.symm
                  · exact hbkj.2.symm
                simp only [hakj, ↓reduceIte, state_symPair hab, true_or]
                apply normSq_inv_sqrt2_quartic
                left
                push_cast
                field_simp [hsqrt2_ne]
                rw [sq, hsqrt2]
              · simp [hakj]
            · intro l _ hl
              simp [Ne.symm hl]
            · intro hg
              exact (hg (Finset.mem_univ _)).elim
          simp_rw [hleaf]
          rw [← Finset.sum_filter]
          have hfilt : Finset.univ.filter (fun a : Fin n => a = k ∨ a = j) = {k, j} := by
            ext a
            simp
          rw [hfilt, Finset.sum_pair hkj]
          norm_num
      calc
        ∑ b : Fin n, ∑ l : Fin n × Fin n, _ = ∑ _b : Fin n, (1 / 2 : ℝ) :=
          Finset.sum_congr rfl fun b _ => hb_val b
        _ = (n : ℝ) * (1 / 2 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc
      ∑ k : Fin n, ∑ l : Fin n × Fin n, _ = ∑ _k : Fin n, (n : ℝ) * (1 / 2 : ℝ) :=
        Finset.sum_congr rfl fun k _ => hk_val k
      _ = ((n : ℝ) ^ 2) * (1 / 2 : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  rw [hscore_sum]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  field_simp

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  unfold fourierLDOIOpt
  apply le_antisymm
  · refine csSup_le ⟨_, optProtocol n hn, rfl⟩ ?_
    rintro _ ⟨T, rfl⟩
    exact fourierLDOISuccess_le_half hn T
  · refine le_csSup ?_ ⟨optProtocol n hn, optProtocol_success n hn⟩
    refine ⟨(1 / 2 : ℝ), ?_⟩
    rintro _ ⟨T, rfl⟩
    exact fourierLDOISuccess_le_half hn T
