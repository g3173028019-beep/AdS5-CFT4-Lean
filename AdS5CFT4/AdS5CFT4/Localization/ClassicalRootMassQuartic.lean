import AdS5CFT4.Localization.ClassicalRootMassTraceMoment
/-! # True fourth root moment for all three classical root systems
The two-body pair sums retain the root's actual length and both
orthogonal parity ensembles. The result displays the same
dual-Coxeter-scaled coefficient for all three, without rank fitting. -/
open Real Finset Filter Set MeasureTheory
noncomputable section
namespace AdS5CFT4.Localization.ClassicalRootMass
open MassRadius MassLinear

theorem pair_square_product{N:ℕ}(x:cartan N):
    (R x)^2=(∑i:Fin N,(x i)^4)+2*∑i:Fin N,∑j∈Ioi i,(x i)^2*(x j)^2:=by
  let f(i j:Fin N):ℝ:=if i<j then (x i)^2*(x j)^2 else 0
  have E(i j:Fin N):(x i)^2*(x j)^2=f i j+f j i+(if j=i then (x i)^4 else 0):=by
    rcases lt_trichotomy i j with H|H|H
    · simp [f,H,not_lt_of_ge H.le,H.ne']
    · subst j;simp [f];ring
    · simp [f,H,not_lt_of_ge H.le,H.ne,mul_comm]
  have F(i:Fin N):∑j,f i j=∑j∈Ioi i,(x i)^2*(x j)^2:=by
    unfold f;rw [←sum_filter];congr 1;ext j;simp
  have T:(∑i:Fin N,∑j:Fin N,(x i)^2*(x j)^2)=
    ∑i:Fin N,∑j:Fin N,(f i j+f j i+(if j=i then (x i)^4 else 0)):=
    sum_congr rfl (fun i _↦sum_congr rfl (fun j _↦E i j))
  have L:(R x)^2=(∑i:Fin N,∑j:Fin N,(x i)^2*(x j)^2):=by
    unfold R
    rw [pow_two,sum_mul];apply sum_congr rfl;intro i _;rw [mul_sum]
  rw [L,T]
  simp only [sum_add_distrib,sum_comm (f:=fun i j↦f j i),sum_ite_eq',mem_univ,ite_true,F]
  simp [mem_univ]
  ring

set_option maxHeartbeats 400000 in
theorem quartic_roots {N:ℕ}(k:ℕ)(x:cartan N):
    (∑r∈roots N k,(rootVal k x r)^4)=
      (2*(N:ℝ)-8+(k:ℝ)^4)*(∑i,(x i)^4)+6*(R x)^2:=by
  rw [root_sum k x (fun z↦z^4)]
  have S(i j:Fin N):(x j-x i)^4+(x j+x i)^4=2*((x i)^4+(x j)^4)+12*(x i)^2*(x j)^2:=by ring
  simp_rw [S]
  simp only [sum_add_distrib,←mul_sum,mul_assoc]
  have A:=pair_of_squares (N:=N) (fun i:Fin N↦(x i)^2)
  unfold R at A
  simp only [←pow_mul,show (2:ℕ)*2=4 by decide,sum_add_distrib,←mul_sum] at A
  rw [A]
  have B:=pair_square_product x
  simp only [←mul_sum] at B
  rw [B]
  by_cases K:k=0
  · simp [K];ring
  · simp [K,mul_pow,←mul_sum];ring

theorem coord4_int(N e:ℕ)(i:Fin N):Integrable (fun x:cartan N↦(x i)^4) (rootMeasure N e):=by
  apply (radial_int N e 2).mono' ((continuous_apply i).pow 4).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs]
  change |(x i)^4|≤(R x)^2
  rw [abs_of_nonneg (by positivity : 0≤(x i)^4)]
  have H:(x i)^2≤R x:=single_le_sum (fun _ _↦sq_nonneg _) (mem_univ i)
  have T:=pow_le_pow_left₀ (sq_nonneg _) H 2
  simpa [←pow_mul] using T
theorem physical_root_four(N k:ℕ)(K:k≤2)(N0:0<N):
    momentRoot N k 2=(5*(hEff N k)^2)*colorDim N (parity k):=by
  unfold momentRoot
  rw [←integral_finsetSum _ (fun r _↦root_even_integrable k K r 2)]
  have A(x:cartan N):(∑r∈roots N k,(rootVal k x r)^(2*2))=
      (2*(N:ℝ)-8+(k:ℝ)^4)*(∑i,(x i)^4)+6*(R x)^2:=quartic_roots k x
  simp_rw [A]
  have I:=integrable_finsetSum univ (fun i _↦coord4_int N (parity k) i)
  rw [integral_add (I.const_mul _) ((radial_int N (parity k) 2).const_mul _),integral_const_mul,integral_const_mul,
    trace_four N (parity k) (parity_le k) N0,radial_measured]
  simp only [μ,P]
  field_simp [(part_pos N (parity k) (parity_le k)).ne']
  interval_cases k <;> norm_num [hEff,parity,Tfour,step,colorDim] <;> ring
#print axioms quartic_roots
#print axioms physical_root_four
end AdS5CFT4.Localization.ClassicalRootMass
