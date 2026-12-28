import AdS5CFT4.Moduli.CoulombInstantonColors
/-! Genuine fixed singular-gauge BPST connection and Coulomb
adjoint scalar profile. The covariant gradient arises from
literal original derivative and color commutator, for r²>0. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombInstanton
open AdS5CFT4.Localization.BPSTConnection
open AdS4CFT3.OneLoop.Frame (eps)
open Real Finset Filter
open scoped BigOperators Topology

def coeff(ρ:ℝ)(x:X):ℝ:=2*ρ^2/(n2 x*D ρ x)
def singularA(ρ:ℝ)(x:X)(a:Fin 3)(i:Fin 4):ℝ:=coeff ρ x*barLine a i x
def scalarProfile(ρ:ℝ)(v:Color)(x:X)(a:Fin 3):ℝ:=n2 x/(D ρ x)*v a

def gradientFactor(ρ:ℝ)(x:X):ℝ:=2*ρ^2/(D ρ x)^2

def covGradient(ρ:ℝ)(v:Color)(x:X)(i:Fin 4)(a:Fin 3):ℝ:=
  coordD i (fun y=>scalarProfile ρ v y a) x+
    cross (fun b=>singularA ρ x b i) (fun c=>scalarProfile ρ v x c) a

theorem shift_n2(x:X)(i:Fin 4)(t:ℝ):n2 (shift x i t)=n2 x+2*x i*t+t^2:=by
  have H:=shift_D 0 x i t
  simpa [D] using H

theorem shift_barLine(a:Fin 3)(i k:Fin 4)(x:X)(t:ℝ):
    barLine a i (shift x k t)=barLine a i x+barEta a i k*t:=by
  fin_cases k <;>simp [barLine,shift,Fin.sum_univ_four] <;>ring

theorem true_scalar_partial {ρ:ℝ}(rp:0<ρ)(v:Color)(x:X)(i:Fin 4)(a:Fin 3):
    coordD i (fun y=>scalarProfile ρ v y a) x=gradientFactor ρ x*x i*v a:=by
  have dp:=dpos rp x
  have J(s:ℝ):HasDerivAt (fun t:ℝ=>s+2*x i*t+t^2) (2*x i) 0:=by
    convert (((((hasDerivAt_id' (0:ℝ)).const_mul (2*x i)).const_add s).fun_add
      ((hasDerivAt_id' (0:ℝ)).pow 2))) using 1
    norm_num
  unfold coordD scalarProfile gradientFactor
  simp_rw [shift_n2,shift_D]
  apply HasDerivAt.deriv
  have H:=(((J (n2 x)).div (J (D ρ x)) (by simpa using dp.ne')).mul_const (v a))
  apply H.congr_deriv
  norm_num
  field_simp [dp.ne']
  unfold D
  ring_nf <;>simp

theorem cross_smul(k l:ℝ)(u v:Color)(a:Fin 3):
    cross (fun b=>k*u b) (fun c=>l*v c) a=k*l*cross u v a:=by
  fin_cases a <;>norm_num [cross,eps,Fin.sum_univ_three] <;>ring

theorem actual_cov_gradient {ρ:ℝ}(rp:0<ρ)(v:Color)(x:X)(xp:0<n2 x)(i:Fin 4)(a:Fin 3):
    covGradient ρ v x i a=gradientFactor ρ x*covNumerator x v i a:=by
  have dp:=dpos rp x
  unfold covGradient
  rw [true_scalar_partial rp]
  change _+cross (fun b=>coeff ρ x*barLine b i x) (fun c=>n2 x/D ρ x*v c) a=_
  rw [show (fun b=>coeff ρ x*barLine b i x)=(fun b=>coeff ρ x*lines x i b) by rfl,cross_smul]
  have E:coeff ρ x*(n2 x/D ρ x)=gradientFactor ρ x:=by
    unfold coeff gradientFactor
    field_simp [xp.ne',dp.ne'] <;>ring
  rw [E]
  unfold covNumerator
  ring

theorem actual_scalar_norm {ρ:ℝ}(rp:0<ρ)(v:Color)(x:X)(xp:0<n2 x):
    (∑i:Fin 4,∑a:Fin 3,(covGradient ρ v x i a)^2)=
      12*ρ^4*n2 x/(D ρ x)^4*scalarSq v:=by
  simp_rw [actual_cov_gradient rp v x xp,mul_pow,←Finset.mul_sum]
  rw [actual_cov_norm]
  unfold gradientFactor
  ring

#print axioms true_scalar_partial
#print axioms actual_cov_gradient
#print axioms actual_scalar_norm
end AdS5CFT4.Moduli.CoulombInstanton
