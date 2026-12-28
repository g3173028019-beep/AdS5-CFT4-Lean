import AdS5CFT4.Localization.ClassicalRootMassPhysical
/-! # Actual fourth Cartan trace from the even/odd occupied oscillator levels
No universal rank moment is guessed from SU. The original B/C/D measure
has all real exponential moments, and its actual single-coordinate MGF
is differentiated using the proven selected Slater source formula. -/
open Real Finset Filter Set MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.ClassicalRootMass
open MassRadius MassLinear SelectedHermiteIntegral OrientifoldWilson OrientifoldHermiteParity

theorem rootExpSet{N:ℕ}(e:ℕ)(E:e≤1)(j:Fin N):
    integrableExpSet (fun x:cartan N↦x j) (rootMeasure N e)=univ:=by
  ext t
  simp only [integrableExpSet,Set.mem_ofPred_eq,Set.mem_univ,iff_true]
  apply (finite_exp E (singleSource j t)).congr
  filter_upwards with x
  congr 1
  unfold lin singleSource
  simp [ite_mul]
theorem rootMGF{N:ℕ}(e:ℕ)(E:e≤1)(j:Fin N)(t:ℝ):
    mgf (fun x:cartan N↦x j) (rootMeasure N e) t=sourceI (chosen e N) (singleSource j t):=by
  unfold mgf sourceI
  rw [measured_root]
  simp_rw [actual_source_exp,measure_weight e E]
theorem traceMoment_formula(N e p:ℕ)(E:e≤1)(N0:0<N):
    (∑j:Fin N,∫x:cartan N,(x j)^p ∂rootMeasure N e)/rootPartition N e=
      ∑j:Fin N,iteratedDeriv p (orbital (occupation e j)) 0:=by
  have H(j:Fin N):ContDiffAt ℝ p (mgf (fun x:cartan N↦x j) (rootMeasure N e)) 0:=
    (analyticAt_mgf (by rw [rootExpSet e E];simp)).contDiffAt
  have T: expMean (chosen e N) =
      fun t↦(∑j:Fin N,mgf (fun x:cartan N↦x j) (rootMeasure N e) t)*(N*rootPartition N e)⁻¹:=by
    funext t
    unfold expMean
    simp_rw [rootMGF e E,ClassicalRootMass.part_exact N e E,div_eq_mul_inv]
  have T1 := congrArg (fun f:ℝ→ℝ↦iteratedDeriv p f 0) T
  simp only [iteratedDeriv_mul_const_field,iteratedDeriv_fun_sum (fun j _↦H j)] at T1
  have Q(j:Fin N):iteratedDeriv p (mgf (fun x:cartan N↦x j) (rootMeasure N e)) 0=
      ∫x:cartan N,(x j)^p ∂rootMeasure N e:=iteratedDeriv_mgf_zero (by rw [rootExpSet e E];simp) p
  simp_rw [Q] at T1
  have V: expMean (chosen e N) = fun t↦(∑j:Fin N,orbital (occupation e j) t)*(N:ℝ)⁻¹:=by
    funext t
    rw [expMean_trace _ (chosen_injective e N) N0]
    rfl
  have D(j:Fin N):ContDiffAt ℝ p (orbital (occupation e j)) 0:=by
    rw [show orbital (occupation e j)=fun t↦exp (t^2/2)*(laguerre (occupation e j)).eval (-(t^2)) from funext (orbital_laguerre _)]
    simp_rw [laguerre_negative]
    fun_prop
  rw [V,iteratedDeriv_mul_const_field,iteratedDeriv_fun_sum (fun j _↦D j)] at T1
  have nz:(N:ℝ)≠0:=by exact_mod_cast N0.ne'
  field_simp [nz,(part_pos N e E).ne'] at T1 ⊢
  linarith only [T1]

private theorem monomial_four(m:ℕ):
    iteratedDeriv 4 (fun t:ℝ↦t^m*exp (t^2/2)) 0=
      ((4:ℕ).choose m:ℝ)*m.factorial*tiltedMoment (4-m) 0:=by
  rw [iteratedDeriv_fun_mul (f:=fun t:ℝ↦t^m) (g:=fun t↦exp (t^2/2)) (by fun_prop) (by fun_prop)]
  simp_rw [iteratedDeriv_fun_pow_zero,←tiltedMoment_eq_deriv]
  by_cases H:m≤4
  · rw [sum_eq_single m]
    · simp
    · intro i _ I;simp [I]
    · simp [show ¬ 5≤m by omega]
  · rw [sum_eq_zero]
    · simp [Nat.choose_eq_zero_of_lt (by omega:4<m)]
    · intro i hi
      have U:=mem_range_succ_iff.mp hi
      simp [show i≠m by omega]
theorem orbital_four(n:ℕ):
    iteratedDeriv 4 (orbital n) 0=6*(n:ℝ)^2+6*n+3:=by
  have F:orbital n=(fun t↦∑j∈range (n+1),((n.choose j:ℝ)/j.factorial)*(t^(2*j)*exp (t^2/2))):=by
    funext t
    rw [orbital_laguerre,laguerre_negative,mul_sum]
    apply sum_congr rfl;intro j _
    rw [pow_mul];ring
  rw [F,iteratedDeriv_fun_sum (fun _ _↦by fun_prop)]
  simp_rw [iteratedDeriv_const_mul_field,monomial_four]
  let f:=fun j:ℕ↦((n.choose j:ℝ)/j.factorial)*(((4:ℕ).choose (2*j):ℝ)*(2*j).factorial*tiltedMoment (4-2*j) 0)
  change (∑j∈range (n+1),f j)=_
  have C:(∑j∈range (n+1),f j)=∑j∈range 3,f j:=by
    by_cases H:n+1≤3
    · apply sum_subset (range_mono H)
      intro j _ J
      have T:n<j:=by have:=not_lt.mp (mt mem_range.mpr J);omega
      simp [f,Nat.choose_eq_zero_of_lt T]
    · symm
      apply sum_subset (range_mono (by omega))
      intro j _ J
      have T:4<2*j:=by have:=not_lt.mp (mt mem_range.mpr J);omega
      simp [f,Nat.choose_eq_zero_of_lt T]
  rw [C]
  have A:tiltedMoment 2 0=1:=by simpa using tiltedMoment_recurrence 0 0
  have B:tiltedMoment 4 0=3:=by simpa [A] using tiltedMoment_recurrence 2 0
  norm_num [f,sum_range_succ,A,B,Nat.cast_choose_two,show (4:ℕ).choose 2=6 by decide]
  ring

def Tfour(N e:ℕ):ℝ:=(N:ℝ)*(8*(N:ℝ)^2+(12*(e:ℝ)-6)*N+6*(e:ℝ)^2-6*e+1)
theorem sum_four(N e:ℕ):
    (∑j:Fin N,(6*(occupation e j:ℝ)^2+6*(occupation e j:ℝ)+3))=Tfour N e:=by
  induction N with
  | zero=>simp [Tfour]
  | succ N ih=>
    rw [Fin.sum_univ_castSucc]
    simp only [occupation,Fin.val_castSucc,Fin.val_last] at ih ⊢
    rw [ih]
    unfold Tfour
    push_cast
    ring
theorem trace_four(N e:ℕ)(E:e≤1)(N0:0<N):
    (∫x:cartan N,∑j:Fin N,(x j)^4 ∂rootMeasure N e)=Tfour N e*rootPartition N e:=by
  have I(j:Fin N):Integrable (fun x:cartan N↦(x j)^4) (rootMeasure N e):=by
    apply (radial_int N e 2).mono' ((continuous_apply j).pow 4).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs]
    change |(x j)^4|≤(R x)^2
    rw [abs_of_nonneg (by positivity : 0≤(x j)^4)]
    have H:(x j)^2≤R x:=single_le_sum (fun _ _↦sq_nonneg _) (mem_univ j)
    have T:=pow_le_pow_left₀ (sq_nonneg _) H 2
    simpa [←pow_mul] using T
  rw [integral_finsetSum _ (fun j _↦I j)]
  have H:=traceMoment_formula N e 4 E N0
  simp_rw [orbital_four,sum_four] at H
  exact (div_eq_iff (part_pos N e E).ne').1 H
#print axioms traceMoment_formula
#print axioms trace_four
end AdS5CFT4.Localization.ClassicalRootMass
