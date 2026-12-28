import AdS5CFT4.Localization.ExteriorWilson

/-! # Removing the free center for every exterior representation
The charge of Λᵏ is k; the exponent is k², not k. This follows inside
the measured Weyl integral after subtracting the eigenvalue mean. -/
open MeasureTheory Finset Real
open scoped BigOperators
noncomputable section
namespace AdS5CFT4.Localization.ExteriorWilson

def centeredSourceIntegral {N : ℕ} (s : Finset (Fin N)) (t : ℝ) :=
  ∫ x : cartan N, weylWeight x*exp (t*(∑ i∈s,traceFree x i)) ∂gaussianCartan N

def extSU (N k : ℕ) (t : ℝ) :=
  (∑ s∈(univ : Finset (Fin N)).powersetCard k,centeredSourceIntegral s t)/partition N

theorem charge_sum {N : ℕ} (s : Finset (Fin N)) (t : ℝ) :
    ∑ i,charges s t i=(s.card:ℝ)*t := by simp [charges,Finset.sum_ite]

theorem centered_source {N : ℕ} (s : Finset (Fin N)) (t : ℝ) :
    centeredSourceIntegral s t=sourceIntegral (fun i ↦ charges s t i-((s.card:ℝ)*t)/N) := by
  unfold centeredSourceIntegral sourceIntegral
  apply integral_congr_ae
  filter_upwards with x
  rw [sourceWeight,←Real.exp_sum]
  congr 2
  have h : (∑ i,charges s t i*x i)=t*(∑ i∈s,x i) := by
    simp [charges,ite_mul,Finset.sum_ite,Finset.mul_sum]
  simp only [sub_mul,sum_sub_distrib,h,←Finset.mul_sum,traceFree,sum_const,nsmul_eq_mul]
  ring

theorem centered_factor {N : ℕ} (hN : 0<N) (s : Finset (Fin N)) (t : ℝ) :
    centeredSourceIntegral s t=exp (-((s.card:ℝ)*t)^2/(2*N))*sourceIntegral (charges s t) := by
  rw [centered_source,show (fun i ↦ charges s t i-((s.card:ℝ)*t)/N) =
      (fun i ↦ charges s t i+-(((s.card:ℝ)*t)/N)) by rfl,sourceIntegral_common_shift,charge_sum]
  congr 2
  have h : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
  field_simp [h];ring

theorem exterior_SU_factor {N : ℕ} (hN : 0<N) (k : ℕ) (t : ℝ) :
    extSU N k t=exp (-((k:ℝ)*t)^2/(2*N))*extU N k t := by
  rw [extSU,extU,←mul_div_assoc,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro s hs
  rw [centered_factor hN,(Finset.mem_powersetCard.mp hs).2]

theorem normalized_exterior_formula {N : ℕ} (hN : 0<N) (k : ℕ) (t : ℝ) :
    extSU N k t/(N.choose k:ℝ)=exp (-((k:ℝ)*t)^2/(2*N))/(N.choose k:ℝ)*
      ∑ s∈(univ : Finset (Fin N)).powersetCard k,
        ((occupied N t).submatrix (Subtype.val : s → Fin N) Subtype.val).det := by
  rw [exterior_SU_factor hN,finite_exterior_minors];ring

theorem determinant_SU (N : ℕ) (hN : 0<N) (t : ℝ) : extSU N N t=1 := by
  have hs : (univ : Finset (Fin N)).powersetCard N={univ} := by
    rw [←Finset.powersetCard_self];simp
  rw [extSU,hs,sum_singleton,centeredSourceIntegral]
  simp_rw [traceFree_sum hN,mul_zero,exp_zero,mul_one]
  have hz : (∫ x, weylWeight x ∂gaussianCartan N)=partition N := by
    simp [partition,sourceIntegral,sourceWeight]
  rw [hz,div_self (partition_pos N).ne']

#print axioms normalized_exterior_formula
#print axioms determinant_SU
end AdS5CFT4.Localization.ExteriorWilson
