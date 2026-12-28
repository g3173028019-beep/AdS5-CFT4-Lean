import AdS5CFT4.SUSY.SpinningMarginalNullPair
/-! Actual unequal null harmonic pairing, even total degree. The measured
S6 Cartesian moment polynomial has only pairwise contraction exponents;
a coefficient with two different exponents and no third wave is absent
from its literal finite support. Then the independently proved radial
reduction transfers this zero to the physical S³. -/
noncomputable section
namespace AdS5CFT4.SUSY.SpinningMarginal
open MeasureTheory Set BigOperators MvPolynomial Complex
open AdS5CFT4.Protected
open RoundFive (Flavor CP Ex left right covariance null_cov mixedField represented
  meanC polyMean shape tripleFields edgeHom edgeMap covEdges radialMultiplier moment_identity
  polyMean_coeff shape_coeff triple triple_sum spec edge_triple)
open scoped ComplexConjugate

lemma edge_absent(p q:ℕ)(N:p≠q)(V:CP):(edgeHom V).coeff (triple p q 0)=0:=by
  classical
  have E(d:Ex):edgeMap d≠triple p q 0:=by
    intro C
    have A:=DFunLike.congr_fun C 0
    have B:=DFunLike.congr_fun C 1
    have D:=DFunLike.congr_fun C 2
    change d 0+d 2=p at A
    change d 0+d 1=q at B
    change d 1+d 2=0 at D
    omega
  induction V using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [RoundFive.edge_monomial,MvPolynomial.coeff_monomial]
    simp [Ne.symm (E d)]
  | add x y hx hy => rw [map_add,MvPolynomial.coeff_add,hx,hy,add_zero]

lemma actual_s5_unequal_even(z w:Four)(hz:dot z z=0)(hw:dot w w=0)
    (p q n:ℕ)(D:p+q=2*n)(N:p≠q):
    (∫s:S5,RoundFive.harmonic (embed z) s^p*
      RoundFive.harmonic (embed w) s^q ∂RoundFive.angular)=0:=by
  let A:Fin 3→Flavor:=![left (embed z),left (embed w),0]
  let B:Fin 3→Flavor:=![right (embed z),right (embed w),0]
  have hZ:RoundFive.scalar (embed z) (embed z)=0:=by rwa [actual_embedded_dot]
  have hW:RoundFive.scalar (embed w) (embed w)=0:=by rwa [actual_embedded_dot]
  have hn:∀i,covariance (A i) (B i)=0:=by
    intro i
    fin_cases i
    · exact null_cov hZ
    · exact null_cov hW
    · simp [A,B,covariance]
  let e:=triple p q 0
  have hd:∑i,e i=2*n:=by dsimp [e];rw [triple_sum];omega
  have H:=congrArg (fun P:CP=>P.coeff e) (moment_identity A B n hn)
  rw [polyMean_coeff,MvPolynomial.coeff_C_mul,edge_absent p q N,mul_zero,
    shape_coeff _ _ _ hd] at H
  have R:meanC ((e.multinomial:RoundFive.CF)*∏i,tripleFields A B i^e i)=
      (e.multinomial:ℂ)*RoundFive.mean
        (fun s=>RoundFive.harmonic (embed z) s^p*RoundFive.harmonic (embed w) s^q):=by
    change RoundFive.mean _=_
    have J(s:S5):((e.multinomial:RoundFive.CF)*∏i,tripleFields A B i^e i) s=
        (e.multinomial:ℂ)*(RoundFive.harmonic (embed z) s^p*RoundFive.harmonic (embed w) s^q):=by
      simp [ContinuousMap.mul_apply,tripleFields,e,triple,Fin.prod_univ_three,A,B,represented]
    exact (congrArg RoundFive.mean (funext J)).trans (RoundFive.mean_smul _ _)
  rw [R] at H
  have E:(e.multinomial:ℂ)≠0:=by
    intro Z
    have K:=spec e
    rw [Z,zero_mul,hd] at K
    exact (by positivity:((2*n).factorial:ℂ)≠0) K.symm
  have M:= (mul_eq_zero.mp H).resolve_left E
  unfold RoundFive.mean at M
  have pi:(Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
  exact (mul_eq_zero.mp M).resolve_left (pow_ne_zero _ (inv_ne_zero pi))

theorem actual_unequal_even(z w:Four)(hz:dot z z=0)(hw:dot w w=0)
    (p q n:ℕ)(D:p+q=2*n)(N:p≠q):
    (∫s:S,pol z s.val^p*pol w s.val^q ∂angular)=0:=by
  let F:=fun x:T=>pol z x^p*pol w x^q
  have H:=angular_reduce n F (fun r hr x=>by
    unfold F
    rw [pol_hom,pol_hom,mul_pow,mul_pow,←D,pow_add];ring)
  have E:=actual_s5_unequal_even z w hz hw p q n D N
  simp_rw [actual_embedded_wave] at E
  change (∫s:S,F s.val ∂angular)=0
  rw [H]
  change (n+2:ℂ)/(Real.pi:ℂ)*(∫s:S5,pol z (rest s.val)^p*pol w (rest s.val)^q ∂RoundFive.angular)=0
  rw [E,mul_zero]

#print axioms actual_unequal_even
end AdS5CFT4.SUSY.SpinningMarginal
