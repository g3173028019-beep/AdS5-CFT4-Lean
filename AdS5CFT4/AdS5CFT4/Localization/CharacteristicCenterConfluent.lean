import AdS5CFT4.Localization.CharacteristicCenterPolynomial
/-! Collision-safe arbitrary finite-number determinant formula for
the original SU tracefree Gaussian observable, including repeated
sources. Here the U(N) input polynomial is the true compressed
orbital moment determinant, not the distinct-source quotient. Its
inverse center convolution gives the actually measured SU quantity. -/
open Matrix Polynomial Finset MeasureTheory
noncomputable section
namespace AdS5CFT4.Localization.CharacteristicCenter
open WilsonMultiplicative
def oneBody{M:ℕ}(z:cartan M)(h:ℝ):ℝ[X]:=∏a:Fin M,(C (z a+h)-X)
lemma oneBody_eval{M:ℕ}(z:cartan M)(h t:ℝ):(oneBody z h).eval t=∏a,(z a+h-t):=by
  simp [oneBody,Polynomial.eval_prod]
def oneSubset{M:ℕ}(z:cartan M)(s:Finset (Fin M)):ℝ[X]:=∏a∈univ\s,(C (z a)-X)
lemma oneBody_expansion{M:ℕ}(z:cartan M)(h:ℝ):
    oneBody z h=∑s∈(univ:Finset (Fin M)).powerset,C (h^s.card)*oneSubset z s:=by
  unfold oneBody oneSubset
  simp_rw [show ∀a:Fin M, C (z a+h)-X=C h+(C (z a)-X) by intro a;rw [map_add];ring]
  rw [Finset.prod_add]
  simp only [prod_const,←map_pow]
lemma gaussian_sum{ι:Type*}(s:Finset ι)(a:ι→ℝ[X]):
    gaussianPoly (∑i∈s,a i) 0=∑i∈s,gaussianPoly (a i) 0:=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp [gaussianPoly]
  | insert i s I IH=>rw [sum_insert I,sum_insert I,gaussianPoly_add,IH]
def orbitalEntry(N:ℕ){M:ℕ}(z:cartan M)(i j:Fin N):ℝ[X]:=
  ∑s∈(univ:Finset (Fin M)).powerset,
    C (gaussianPoly (hermiteR i.val*hermiteR j.val*oneSubset z s) 0/(i.val.factorial:ℝ))*X^s.card
lemma orbital_entry_actual(N:ℕ){M:ℕ}(z:cartan M)(h:ℝ)(i j:Fin N):
    (orbitalEntry N z i j).eval h=(compressed N (fun t↦(oneBody z h).eval t)) i j:=by
  change (orbitalEntry N z i j).eval h=(∫t:ℝ,hfun i t*hfun j t*(oneBody z h).eval t ∂stdGaussian)/(i.val.factorial:ℝ)
  have A:(∫t:ℝ,hfun i t*hfun j t*(oneBody z h).eval t ∂stdGaussian)=
      gaussianPoly (hermiteR i.val*hermiteR j.val*oneBody z h) 0:=by
    simp [gaussianPoly,hfun]
  rw [A,oneBody_expansion,mul_sum,gaussian_sum,sum_div]
  unfold orbitalEntry
  simp only [Polynomial.eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  apply sum_congr rfl
  intro s _
  rw [show hermiteR i.val*hermiteR j.val*(C (h^s.card)*oneSubset z s)=
      C (h^s.card)*(hermiteR i.val*hermiteR j.val*oneSubset z s) by ring,
    gaussianPoly_C_mul]
  ring
lemma oneBody_admissible(N:ℕ){M:ℕ}(z:cartan M)(h:ℝ):Admissible N (fun t↦(oneBody z h).eval t):=by
  intro i j
  simpa [hfun] using integrable_gaussianPoly (hermiteR i.val*hermiteR j.val*oneBody z h) 0
def measuredU (N:ℕ){M:ℕ}(z:cartan M):ℝ[X]:=
  (Matrix.of fun i j:Fin N↦orbitalEntry N z i j).det
lemma measured_U_eval(N:ℕ){M:ℕ}(z:cartan M)(h:ℝ):(measuredU N z).eval h=fullU N z h:=by
  rw [measuredU,←coe_evalRingHom,RingHom.map_det]
  have E:(Matrix.of fun i j:Fin N↦orbitalEntry N z i j).map (evalRingHom h)=
      compressed N (fun t↦(oneBody z h).eval t):=by
    ext i j
    exact orbital_entry_actual N z h i j
  change ((Matrix.of fun i j:Fin N↦orbitalEntry N z i j).map (evalRingHom h)).det=_
  rw [E,←observable_det (oneBody_admissible N z h)]
  unfold fullU rawU observable insert
  simp_rw [oneBody_eval]
theorem actual_SU_heat_all(N:ℕ)(H:0<N){M:ℕ}(z:cartan M):
    CharacteristicHeat.heat (signedScale N) (scale_ne_zero H) (actualSU N z)=measuredU N z:=by
  apply Polynomial.funext
  intro h
  rw [CharacteristicHeat.heat_eval_actual,measured_U_eval]
  simp_rw [actual_SU_eval]
  exact (normalized_center_convolution H z h).symm
theorem actual_SU_all_sources(N:ℕ)(H:0<N){M:ℕ}(z:cartan M)(h:ℝ):
    fullSU N z h=
      ((CharacteristicHeat.heat (signedScale N) (scale_ne_zero H)).symm (measuredU N z)).eval h:=by
  have E:=congrArg ((CharacteristicHeat.heat (signedScale N) (scale_ne_zero H)).symm) (actual_SU_heat_all N H z)
  rw [LinearEquiv.symm_apply_apply] at E
  rw [←E,actual_SU_eval]
#print axioms measured_U_eval
#print axioms actual_SU_all_sources
end AdS5CFT4.Localization.CharacteristicCenter
