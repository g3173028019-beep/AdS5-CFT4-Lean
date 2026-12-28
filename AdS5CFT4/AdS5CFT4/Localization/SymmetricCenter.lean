import AdS5CFT4.Localization.SymmetricCharacter
/-! # Exact measured center projection of the symmetric trace
Extracted verbatim from SymmetricTracefree so the finite measure can be
used without the unrelated historical D5/Winding large-rank closure. -/
open Real Set Filter MeasureTheory Finset
open scoped Topology BigOperators
noncomputable section
namespace AdS5CFT4.Localization.SymmetricCharacter

def centeredIntegral {N k : ℕ} (p : Sym (Fin N) k) (t : ℝ) := ∫ x : cartan N,
  weylWeight x*exp (∑ i,occupation p t i*traceFree x i) ∂gaussianCartan N

def charSU (N k : ℕ) (t : ℝ) := (∑ p : Sym (Fin N) k,centeredIntegral p t)/partition N
def wilsonSym (N k : ℕ) (t : ℝ) := charSU N k t/(dim N k:ℝ)

theorem one_center {N k : ℕ} (hn : 0<N) (p : Sym (Fin N) k) (t : ℝ) :
    centeredIntegral p t=exp (-(k*t)^2/(2*N))*sourceIntegral (occupation p t) := by
  have N0 : (0:ℝ)<N := by exact_mod_cast hn
  have h : centeredIntegral p t=sourceIntegral (fun i ↦ occupation p t i+(-(k*t)/N)) := by
    unfold centeredIntegral sourceIntegral
    apply integral_congr_ae;filter_upwards with x
    rw [sourceWeight,←Real.exp_sum];congr 2
    unfold traceFree;simp_rw [mul_sub,add_mul,sum_sub_distrib,sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum,weight_sum]
    ring
  rw [h,sourceIntegral_common_shift,weight_sum]
  congr 2;field_simp;ring

theorem character_center {N k : ℕ} (hn : 0<N) (t : ℝ) :
    charSU N k t=exp (-(k*t)^2/(2*N))*charU N k t := by
  simp only [charSU,one_center hn,charU,←Finset.mul_sum];ring

theorem dim_pos {N : ℕ} (hn : 0<N) (k : ℕ) : 0<dim N k := by rw [dimension];exact Nat.choose_pos (by omega)

theorem physical_sandwich {N k : ℕ} (hn : 0<N) (hk : 0<k) (t : ℝ) :
    N*wilsonSU N (k*t)/(dim N k:ℝ)≤wilsonSym N k t ∧ wilsonSym N k t≤N*wilsonSU N (k*t) := by
  have d : (0:ℝ)<dim N k := by exact_mod_cast dim_pos hn k
  let e := exp (-((k:ℝ)*t)^2/(2*N))
  have l := mul_le_mul_of_nonneg_left (trace_lower hn hk t) (exp_pos (-((k:ℝ)*t)^2/(2*N))).le
  have h := mul_le_mul_of_nonneg_left (trace_upper (k:=k) hn t) (exp_pos (-((k:ℝ)*t)^2/(2*N))).le
  rw [wilsonSym,character_center hn,wilsonSU_factor _ hn]
  constructor
  · apply div_le_div_of_nonneg_right _ d.le
    exact (show (N:ℝ)*(_*wilson N (k*t))=_*((N:ℝ)*wilson N (k*t)) by ring).le.trans l
  · apply (div_le_iff₀ d).mpr
    exact h.trans_eq (by ring)

#print axioms character_center
#print axioms physical_sandwich
end AdS5CFT4.Localization.SymmetricCharacter
