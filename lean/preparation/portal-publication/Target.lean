import Mathlib

open scoped BigOperators
open Matrix

noncomputable def fourierLDOIEntry (n : ℕ) (i k : Fin n) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (i.val : ℂ) * (k.val : ℂ) / (n : ℂ)) /
    (Real.sqrt (n : ℝ) : ℂ)

noncomputable def fourierLDOIState {n : ℕ} (l : (Fin n × Fin n)) : (Fin n × Fin n → ℂ) :=
  if l.1 = l.2 then fun p => if p.1 = p.2 then fourierLDOIEntry n l.1 p.1 else 0
  else if l.1 < l.2 then fun p =>
    ((Pi.single (l.1,l.2) (1 : ℂ) : Fin n × Fin n → ℂ) p +
      (Pi.single (l.2,l.1) (1 : ℂ) : Fin n × Fin n → ℂ) p) / (Real.sqrt 2 : ℂ)
  else fun p =>
    ((Pi.single (l.2,l.1) (1 : ℂ) : Fin n × Fin n → ℂ) p -
      (Pi.single (l.1,l.2) (1 : ℂ) : Fin n × Fin n → ℂ) p) / (Real.sqrt 2 : ℂ)

/-- A finite tree of complete local Kraus instruments with a label guessed at each leaf. -/
inductive FourierLDOIProtocol (n : ℕ) : Type
  | leaf (guess : (Fin n × Fin n)) : FourierLDOIProtocol n
  | alice {m : ℕ} (K : Fin m → Matrix (Fin n) (Fin n) ℂ)
      (complete : ∑ a, (K a).conjTranspose * K a = 1)
      (next : Fin m → FourierLDOIProtocol n) : FourierLDOIProtocol n
  | bob {m : ℕ} (K : Fin m → Matrix (Fin n) (Fin n) ℂ)
      (complete : ∑ a, (K a).conjTranspose * K a = 1)
      (next : Fin m → FourierLDOIProtocol n) : FourierLDOIProtocol n

noncomputable def fourierLDOIActA {n : ℕ} (K : Matrix (Fin n) (Fin n) ℂ) (v : (Fin n × Fin n → ℂ)) : (Fin n × Fin n → ℂ) :=
  fun p => ∑ a, K p.1 a * v (a,p.2)
noncomputable def fourierLDOIActB {n : ℕ} (K : Matrix (Fin n) (Fin n) ℂ) (v : (Fin n × Fin n → ℂ)) : (Fin n × Fin n → ℂ) :=
  fun p => ∑ b, K p.2 b * v (p.1,b)
noncomputable def fourierLDOIMass {n : ℕ} (v : (Fin n × Fin n → ℂ)) : ℝ := ∑ p, Complex.normSq (v p)

noncomputable def fourierLDOIScore {n : ℕ} (l : (Fin n × Fin n)) : FourierLDOIProtocol n → (Fin n × Fin n → ℂ) → ℝ
  | .leaf g, v => if g = l then fourierLDOIMass v else 0
  | .alice K _ next, v => ∑ a, fourierLDOIScore l (next a) (fourierLDOIActA (K a) v)
  | .bob K _ next, v => ∑ a, fourierLDOIScore l (next a) (fourierLDOIActB (K a) v)

noncomputable def fourierLDOISuccess (n : ℕ) (T : FourierLDOIProtocol n) : ℝ :=
  (1 / (n : ℝ)^2) * ∑ l, fourierLDOIScore l T (fourierLDOIState l)

/-- Supremum of the average success probabilities over the finite protocol trees. -/
noncomputable def fourierLDOIOpt (n : ℕ) : ℝ := sSup (Set.range (fourierLDOISuccess n))

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 3 ≤ n → fourierLDOIOpt n = (1 / 2 : ℝ)
