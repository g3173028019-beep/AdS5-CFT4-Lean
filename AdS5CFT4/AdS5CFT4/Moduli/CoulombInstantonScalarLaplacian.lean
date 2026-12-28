import AdS5CFT4.Moduli.CoulombInstantonScalar
/-! True covariant second derivative in singular gauge, rather
than inferring the radial scalar equation from a chosen profile.
Differentiate the actual D_i φ on its regular open domain,
then independently sum both divergence and gauge terms. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombInstanton
open AdS5CFT4.Localization.BPSTConnection
open AdS4CFT3.OneLoop.Frame (eps)
open Real Finset Filter
open scoped BigOperators Topology

theorem shift_covNumerator(x:X)(v:Color)(i:Fin 4)(a:Fin 3)(t:ℝ):
    covNumerator (shift x i t) v i a=covNumerator x v i a+v a*t:=by
  have H(b:Fin 3):barEta b i i=0:=by linarith [barSkew b i i]
  unfold covNumerator cross lines
  -- True linear angular lines are unchanged in the same coordinate.
  have E(b:Fin 3):barLine b i (shift x i t)=barLine b i x:=by rw [shift_barLine,H b,zero_mul,add_zero]
  rw [show shift x i t i=x i+t by simp [shift]]
  simp_rw [E]
  ring

theorem factor_jet {ρ:ℝ}(rp:0<ρ)(x:X)(i:Fin 4):
    HasDerivAt (fun t=>gradientFactor ρ (shift x i t)) (-8*ρ^2*x i/(D ρ x)^3) 0:=by
  have dp:=dpos rp x
  have J:HasDerivAt (fun t:ℝ=>D ρ x+2*x i*t+t^2) (2*x i) 0:=by
    convert ((((hasDerivAt_id' (0:ℝ)).const_mul (2*x i)).const_add (D ρ x)).fun_add
      ((hasDerivAt_id' (0:ℝ)).pow 2)) using 1
    norm_num
  unfold gradientFactor
  simp_rw [shift_D]
  have H:=((hasDerivAt_const (0:ℝ) (2*ρ^2)).fun_div
    (J.pow 2) (by simpa using pow_ne_zero 2 dp.ne'))
  apply H.congr_deriv
  norm_num
  field_simp [dp.ne']
  ring

theorem actual_cov_partial {ρ:ℝ}(rp:0<ρ)(v:Color)(x:X)(xp:0<n2 x)(i:Fin 4)(a:Fin 3):
    coordD i (fun y=>covGradient ρ v y i a) x=
      (-8*ρ^2*x i/(D ρ x)^3)*covNumerator x v i a+gradientFactor ρ x*v a:=by
  unfold coordD
  have J:HasDerivAt (fun t=>covNumerator (shift x i t) v i a) (v a) 0:=by
    simp_rw [shift_covNumerator]
    simpa using ((hasDerivAt_id' (0:ℝ)).const_mul (v a)).const_add (covNumerator x v i a)
  have H:=((factor_jet rp x i).fun_mul J)
  have H0:shift x i 0=x:=by funext k;simp [shift]
  rw [H0] at H
  apply HasDerivAt.deriv
  apply H.congr_of_eventuallyEq
  have C:ContinuousAt (fun t:ℝ=>n2 (shift x i t)) 0:=by
    simp_rw [shift_n2]
    fun_prop
  have EV:∀ᶠ t in 𝓝 (0:ℝ),0<n2 (shift x i t):=
    continuousAt_const.eventually_lt C (by simpa [H0] using xp)
  exact EV.mono (fun t h=>actual_cov_gradient rp v _ h i a)

theorem radial_cov_sum(x:X)(v:Color)(a:Fin 3):
    (∑i:Fin 4,x i*covNumerator x v i a)=n2 x*v a:=by
  unfold covNumerator
  simp_rw [mul_add,Finset.sum_add_distrib,cross_radial_sum]
  unfold n2
  rw [add_zero,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem actual_divergence {ρ:ℝ}(rp:0<ρ)(v:Color)(x:X)(xp:0<n2 x)(a:Fin 3):
    (∑i:Fin 4,coordD i (fun y=>covGradient ρ v y i a) x)=
      8*ρ^4/(D ρ x)^3*v a:=by
  simp_rw [actual_cov_partial rp v x xp,Finset.sum_add_distrib]
  have E:(∑i:Fin 4,-8*ρ^2*x i/(D ρ x)^3*covNumerator x v i a)=
      (-8*ρ^2/(D ρ x)^3)*(∑i:Fin 4,x i*covNumerator x v i a):=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [E,radial_cov_sum]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  unfold gradientFactor
  field_simp [(dpos rp x).ne']
  unfold D
  ring

theorem cross_covNumerator(x:X)(v:Color)(i:Fin 4)(a:Fin 3):
    cross (lines x i) (covNumerator x v i) a=
      x i*cross (lines x i) v a+cross (lines x i) (cross (lines x i) v) a:=by
  fin_cases a <;>norm_num [covNumerator,cross,eps,Fin.sum_univ_three] <;>ring

theorem actual_gauge_contraction {ρ:ℝ}(rp:0<ρ)(v:Color)(x:X)(xp:0<n2 x)(a:Fin 3):
    (∑i:Fin 4,cross (fun b=>singularA ρ x b i) (fun c=>covGradient ρ v x i c) a)=
      -8*ρ^4/(D ρ x)^3*v a:=by
  simp_rw [actual_cov_gradient rp v x xp,singularA]
  change (∑i:Fin 4,cross (fun b=>coeff ρ x*lines x i b)
    (fun c=>gradientFactor ρ x*covNumerator x v i c) a)=_
  simp_rw [cross_smul,cross_covNumerator,←Finset.mul_sum,Finset.sum_add_distrib,cross_radial_sum,cross_square_sum,zero_add]
  unfold coeff gradientFactor
  field_simp [xp.ne',(dpos rp x).ne']
  ring

def covLaplacian(ρ:ℝ)(v:Color)(x:X)(a:Fin 3):ℝ:=
  ∑i:Fin 4,(coordD i (fun y=>covGradient ρ v y i a) x+
    cross (fun b=>singularA ρ x b i) (fun c=>covGradient ρ v x i c) a)

theorem actual_covLaplacian_zero {ρ:ℝ}(rp:0<ρ)(v:Color)(x:X)(xp:0<n2 x)(a:Fin 3):
    covLaplacian ρ v x a=0:=by
  unfold covLaplacian
  rw [Finset.sum_add_distrib,actual_divergence rp v x xp,actual_gauge_contraction rp v x xp]
  ring

#print axioms actual_cov_partial
#print axioms actual_divergence
#print axioms actual_gauge_contraction
#print axioms actual_covLaplacian_zero
end AdS5CFT4.Moduli.CoulombInstanton
