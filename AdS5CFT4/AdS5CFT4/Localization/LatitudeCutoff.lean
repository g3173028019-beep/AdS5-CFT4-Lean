import AdS5CFT4.Localization.LatitudeDisk
/-! # Equal *invariant* areas of the two excised caps
Matching equal cylinder coordinate cutoffs gives a finite spurious answer.
The comparison here is made before removing either tip cutoff. -/
open Real Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.LatitudeCutoff
open LatitudeDisk
def z (a : ℝ) := (1-a)/(1+a)
def tip (c a : ℝ) := strip c (z a) 1
def D (c a : ℝ) := (1-a)*(1+c+(1-c)*a)
def matchA (c a : ℝ) := 2*a/(D c a+2*a)
def radial (a : ℝ) := -log a/2
theorem posD {c a : ℝ} (C : c∈Icc (0:ℝ) 1) (A : a∈Ioo (0:ℝ) 1) : 0<D c a := by
  apply mul_pos (sub_pos.mpr A.2)
  have := mul_nonneg (sub_nonneg.mpr C.2) A.1.le; linarith [C.1]
theorem tip_exact {c a : ℝ} (C : c∈Icc (0:ℝ) 1) (A : a∈Ioo (0:ℝ) 1) :
    tip c a=8*π*a/D c a := by
  have AZ : z a∈Ioc (0:ℝ) 1 := ⟨div_pos (sub_pos.mpr A.2) (by positivity [A.1]),
    (div_le_iff₀ (by positivity [A.1] : 0<1+a)).mpr (by linarith [A.1])⟩
  rw [tip,cap C AZ];unfold z q D
  have B := (posD C A).ne';unfold D at B
  have Z : 0 < (1-a)/(1+a) := AZ.1
  have R : 1 + c * ((1-a)/(1+a))≠0 := by positivity [C.1]
  have R2 : 0 < 1+c+(1-c)*a := by have := mul_nonneg (sub_nonneg.mpr C.2) A.1.le;linarith [C.1]
  have R3 : 1+a-a*c+c≠0 := by linarith only [show 0<1+a-a*c+c by nlinarith [R2]]
  field_simp [R,B,(sub_pos.mpr A.2).ne',R2.ne',show 1+a≠0 by positivity [A.1]] <;> ring_nf <;> field_simp [R3] <;> ring
theorem match_range {c a : ℝ} (C : c∈Icc (0:ℝ) 1) (A : a∈Ioo (0:ℝ) 1) :
    matchA c a∈Ioo (0:ℝ) 1 := by
  have d:=posD C A;have h:=A.1
  exact ⟨by unfold matchA;positivity, (div_lt_one (by positivity : 0<D c a+2*a)).mpr (by linarith)⟩
theorem equal_area {c a : ℝ} (C : c∈Icc (0:ℝ) 1) (A : a∈Ioo (0:ℝ) 1) :
    tip 1 (matchA c a)=tip c a := by
  have h:=A.1;have m:=match_range C A;have d:=posD C A
  rw [tip_exact (show (1:ℝ)∈Icc (0:ℝ) 1 by simp) m,tip_exact C A]
  simp only [D,sub_self,zero_mul,add_zero,one_add_one_eq_two]
  change 8*π*matchA c a/((1-matchA c a)*2)=8*π*a/D c a
  unfold matchA;field_simp [d.ne', show D c a+2*a≠0 by positivity] <;> ring
theorem radial_ratio {c a : ℝ} (C : c∈Icc (0:ℝ) 1) (A : a∈Ioo (0:ℝ) 1) :
    radial (matchA c a)-radial a=log ((D c a+2*a)/2)/2 := by
  have d:=posD C A;have h:=A.1
  rw [radial,radial,show -log (matchA c a)/2 - -log a/2=(log a-log (matchA c a))/2 by ring,
    ←Real.log_div h.ne' (match_range C A).1.ne']
  congr 2;unfold matchA;field_simp
theorem residual {c : ℝ} (C : c∈Icc (0:ℝ) 1) :
    Tendsto (fun a ↦radial (matchA c a)-radial a) (𝓝[>] (0:ℝ)) (𝓝 (log ((1+c)/2)/2)) := by
  let F := fun a ↦ log ((D c a+2*a)/2)/2
  have cont : ContinuousAt F 0 := by
    apply ContinuousAt.div_const
    apply ContinuousAt.log
    · unfold D;fun_prop
    · simp only [D,sub_zero,mul_zero,add_zero,one_mul];positivity [C.1]
  have H:=cont.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  simp only [F,D,mul_zero,add_zero,sub_zero,one_mul] at H
  apply H.congr';filter_upwards [self_mem_nhdsWithin,(gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with a h0 h1
  exact (radial_ratio C ⟨h0,h1⟩).symm
#print axioms equal_area
#print axioms residual
end AdS5CFT4.Localization.LatitudeCutoff

