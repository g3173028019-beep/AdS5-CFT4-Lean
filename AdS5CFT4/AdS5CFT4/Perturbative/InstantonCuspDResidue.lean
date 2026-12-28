import AdS5CFT4.Perturbative.InstantonCuspRadial

/-! # The leading double pole of the actual source D-function

The source's positive Schwinger expression (C.5) has prefactor
2K=π²Γ(p+q−2)/(Γ(p)²Γ(q)²) and μ^(2a), a=−ε. Its opposite-invariant
powers are already absorbed into the two true radial weights by
pair_weight. This is a controlled leading-pole theorem; neither
the single pole nor the finite logarithmic part of (C.6) is assumed
or derived.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.InstantonCusp
open Real Set MeasureTheory Filter
open scoped Topology BigOperators

def Dpref (p q : ℝ) := π^2*Gamma (p+q-2)/(Gamma p^2*Gamma q^2)

def regulatedD (a p q S T μ : ℝ) :=
  Dpref p q*μ^(2*a)*(∫ z,fullRaw a p q S T z ∂radialMeasure)

def residueGamma (p q : ℝ) := Gamma (p+q-2)/(Gamma p*Gamma q)

theorem scale_limit {μ : ℝ} (hμ : 0<μ) :
    Tendsto (fun a=>μ^(2*a)) rightZero (𝓝 1) := by
  have I : Tendsto (fun a:ℝ=>a) rightZero (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have L : Tendsto (fun a:ℝ=>log μ*(2*a)) rightZero (𝓝 0) := by
    simpa using (I.const_mul 2).const_mul (log μ)
  have C := Real.continuous_exp.continuousAt.tendsto.comp L
  simpa [Function.comp_def,Real.rpow_def_of_pos hμ] using C

theorem actual_D_double_pole {p q S T μ : ℝ} (hp : 1/2<p) (hq : 1/2<q)
    (hS : 0<S) (hT : 0<T) (hμ : 0<μ) :
    Tendsto (fun a=>a^2*regulatedD a p q S T μ) rightZero
      (𝓝 (2*π^2*residueGamma p q)) := by
  have E:=((scale_limit hμ).mul (actual_raw_double_pole hp hq hS hT)).const_mul (Dpref p q)
  have L : Dpref p q*(1*(2*Gamma p*Gamma q))=2*π^2*residueGamma p q := by
    unfold Dpref residueGamma
    field_simp [(Gamma_pos_of_pos (by linarith : 0<p)).ne',
      (Gamma_pos_of_pos (by linarith : 0<q)).ne'] <;>ring
  rw [L] at E
  apply E.congr'
  exact Eventually.of_forall (fun a=>by unfold regulatedD;ring)

def ratioNat (i j : ℕ) : ℝ :=
  if i+j=0 then 0 else ((i+j-1).factorial:ℝ)/(i.factorial*j.factorial)

theorem gamma_ratio_nat {i j : ℕ} (h : i+j≠0) :
    residueGamma ((i:ℝ)+1) ((j:ℝ)+1)=ratioNat i j := by
  have P : i+j-1+1=i+j := by omega
  have P' : ((i+j-1:ℕ):ℝ)+1=(i:ℝ)+(j:ℝ) := by exact_mod_cast P
  unfold residueGamma ratioNat
  rw [if_neg h,show ((i:ℝ)+1)+((j:ℝ)+1)-2=(i+j-1:ℕ)+1 by linarith]
  rw [Real.Gamma_nat_eq_factorial,Real.Gamma_nat_eq_factorial,Real.Gamma_nat_eq_factorial]

/-- f₁₁=0 for both source top-component tables; deliberately exclude
the ill-defined p=q=1 individual modulus integral rather than use
a formal zero times an infinite integral. -/
def termD (a : ℝ) (i j : ℕ) (S T μ : ℝ) :=
  if i+j=0 then 0 else regulatedD a ((i:ℝ)+1) ((j:ℝ)+1) S T μ

theorem term_pole (i j : ℕ) {S T μ : ℝ} (hS : 0<S) (hT : 0<T) (hμ : 0<μ) :
    Tendsto (fun a=>a^2*termD a i j S T μ) rightZero (𝓝 (2*π^2*ratioNat i j)) := by
  by_cases h : i+j=0
  · simp [termD,ratioNat,h,tendsto_const_nhds]
  · simp only [termD,h,if_false,←gamma_ratio_nat h]
    apply actual_D_double_pole _ _ hS hT hμ
    all_goals
      have K : 0≤(i:ℝ) := by positivity
      have L : 0≤(j:ℝ) := by positivity
      linarith

def weightedRatio {n : ℕ} (F : Fin n→Fin n→ℤ) :=
  ∑ i,∑ j,(F i j:ℝ)*ratioNat i.val j.val

def weightedD {n : ℕ} (F : Fin n→Fin n→ℤ) (a S T μ : ℝ) :=
  ∑ i,∑ j,(F i j:ℝ)*termD a i.val j.val S T μ

theorem finite_sum_limit {ι : Type*} (I : Finset ι) (f : ℝ→ι→ℝ) (g : ι→ℝ)
    (H : ∀ i∈I,Tendsto (fun a=>f a i) rightZero (𝓝 (g i))) :
    Tendsto (fun a=>∑ i∈I,f a i) rightZero (𝓝 (∑ i∈I,g i)) := by
  classical
  induction I using Finset.induction with
  | empty=>simp
  | insert i I hi ih=>
    simp only [Finset.sum_insert hi]
    exact (H i (Finset.mem_insert_self _ _)).add
      (ih (fun a ha=>H a (Finset.mem_insert_of_mem ha)))

theorem weighted_pole {n : ℕ} (F : Fin n→Fin n→ℤ) {S T μ : ℝ}
    (hS : 0<S) (hT : 0<T) (hμ : 0<μ) :
    Tendsto (fun a=>a^2*weightedD F a S T μ) rightZero
      (𝓝 (2*π^2*weightedRatio F)) := by
  unfold weightedD weightedRatio
  simp_rw [Finset.mul_sum]
  apply finite_sum_limit
  intro i _
  apply finite_sum_limit
  intro j _
  have H := (term_pole i.val j.val hS hT hμ).const_mul (F i j:ℝ)
  simpa [mul_assoc,mul_left_comm,mul_comm] using H

#print axioms actual_D_double_pole
#print axioms weighted_pole
end AdS5CFT4.Perturbative.InstantonCusp
