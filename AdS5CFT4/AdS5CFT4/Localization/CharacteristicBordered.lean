import AdS5CFT4.Localization.CharacteristicAlternant
/-! Integrate precisely the N true Gaussian rows of the expanded
(N+M)-dimensional characteristic alternant. The other M rows stay
as external evaluation sources. The bordered determinant therefore
has a genuine Gaussian moment block, not a polynomial interpolation
ansatz for the expectation. -/
noncomputable section
open Matrix Polynomial Finset MeasureTheory
open scoped Matrix
namespace AdS5CFT4.Localization.Characteristic
open WilsonMultiplicative ChiralSlater
abbrev sgn {α:Type*}[Fintype α][DecidableEq α](p:Equiv.Perm α):ℝ:=((p.sign:ℤ):ℝ)
def moment(a b:ℕ):ℝ:=∫t,hfun a t*hfun b t ∂stdGaussian
lemma moment_integrable(a b:ℕ):Integrable (fun t↦hfun a t*hfun b t) stdGaussian:=orbit_int a b
lemma moment_exact(a b:ℕ):moment a b=(if a=b then (a.factorial:ℝ) else 0):=by
  simpa [moment,hfun,hermiteGram,gaussianPoly,Polynomial.eval_mul] using hermiteGram_zero_source a b
def border{N M:ℕ}(p:Equiv.Perm (Fin N))(z:cartan M):
    Matrix (ColorPair N M) (ColorPair N M) ℝ:=fun i j↦
  Sum.elim (fun a↦moment (p a).val (orbDegree j)) (fun a↦hfun (orbDegree j) (z a)) i
def weightAlt{N M:ℕ}(p:Equiv.Perm (Fin N))(z:cartan M)(x:cartan N):ℝ:=
  (∏i,hfun (p i).val (x i))*(evalBlock (hermiteBasis N M) x z).det
def fixedSourceFactor{N M:ℕ}(q:Equiv.Perm (ColorPair N M))(z:cartan M):ℝ:=
  sgn q*∏a,hfun (orbDegree (q (Sum.inr a))) (z a)
def mixedSector{N M:ℕ}(p:Equiv.Perm (Fin N))(q:Equiv.Perm (ColorPair N M))(z:cartan M)(x:cartan N):ℝ:=
  fixedSourceFactor q z*∏i,hfun (p i).val (x i)*hfun (orbDegree (q (Sum.inl i))) (x i)
lemma weighted_expand{N M:ℕ}(p:Equiv.Perm (Fin N))(z:cartan M)(x:cartan N):
    weightAlt p z x=∑q,mixedSector p q z x:=by
  unfold weightAlt
  rw [←Matrix.det_transpose,Matrix.det_apply',mul_sum]
  apply sum_congr rfl
  intro q _
  rw [Fintype.prod_sum_type]
  unfold mixedSector fixedSourceFactor
  rw [prod_mul_distrib]
  simp only [Matrix.transpose_apply,evalBlock,hermiteBasis,sourcePoint,Sum.elim_inl,Sum.elim_inr,hfun]
  ring
lemma sector_L1{N M:ℕ}(p:Equiv.Perm (Fin N))(q:Equiv.Perm (ColorPair N M))(z:cartan M):
    Integrable (mixedSector p q z) (gaussianCartan N):=
  (Integrable.fintype_prod
    (f:=fun i:Fin N↦fun t:ℝ↦hfun (p i).val t*hfun (orbDegree (q (Sum.inl i))) t)
    (fun i↦moment_integrable _ _)).const_mul _
lemma weighted_L1{N M:ℕ}(p:Equiv.Perm (Fin N))(z:cartan M):
    Integrable (weightAlt p z) (gaussianCartan N):=by
  have E:weightAlt p z=(fun x↦∑q,mixedSector p q z x):=funext (weighted_expand p z)
  rw [E]
  exact integrable_finsetSum _ (fun q _↦sector_L1 p q z)
lemma sector_integral{N M:ℕ}(p:Equiv.Perm (Fin N))(q:Equiv.Perm (ColorPair N M))(z:cartan M):
    (∫x,mixedSector p q z x ∂gaussianCartan N)=
      fixedSourceFactor q z*∏i,moment (p i).val (orbDegree (q (Sum.inl i))):=by
  unfold mixedSector moment
  rw [integral_const_mul]
  congr 1
  exact integral_fin_nat_prod_eq_prod (μ:=fun _:Fin N↦stdGaussian)
    (fun i t↦hfun (p i).val t*hfun (orbDegree (q (Sum.inl i))) t)
lemma weighted_integral{N M:ℕ}(p:Equiv.Perm (Fin N))(z:cartan M):
    (∫x,weightAlt p z x ∂gaussianCartan N)=(border p z).det:=by
  simp_rw [weighted_expand]
  rw [integral_finsetSum _ (fun q _↦sector_L1 p q z)]
  simp_rw [sector_integral]
  rw [←Matrix.det_transpose,Matrix.det_apply']
  apply sum_congr rfl
  intro q _
  rw [Fintype.prod_sum_type]
  simp [fixedSourceFactor,border,Matrix.transpose_apply]
  ring
lemma perm_border{N M:ℕ}(p:Equiv.Perm (Fin N))(z:cartan M):
    (border p z).det=eps p*(border (N:=N) 1 z).det:=by
  let s:Equiv.Perm (ColorPair N M):=Equiv.Perm.sumCongr p 1
  have E:border p z=(border (N:=N) 1 z).submatrix s id:=by
    ext i j
    cases i <;> rfl
  rw [E,Matrix.det_permute]
  have S:s.sign=p.sign:=by simp [s,Equiv.Perm.sign_sumCongr]
  rw [S]
theorem actual_border_integral{N M:ℕ}(z:cartan M):
    (∫x:cartan N,(Matrix.vandermonde x).det*(evalBlock (hermiteBasis N M) x z).det ∂gaussianCartan N)=
      (N.factorial:ℝ)*(border (N:=N) 1 z).det:=by
  have E(x:cartan N):(Matrix.vandermonde x).det*(evalBlock (hermiteBasis N M) x z).det=
      ∑p:Equiv.Perm (Fin N),eps p*weightAlt p z x:=by
    rw [←vacuum x,ChiralSlater.expansion,sum_mul]
    apply sum_congr rfl
    intro p _
    simp [ground,wave,weightAlt,mul_assoc]
  simp_rw [E]
  rw [integral_finsetSum _ (fun p _↦(weighted_L1 p z).const_mul _)]
  calc
    _=∑p:Equiv.Perm (Fin N),(border (N:=N) 1 z).det:=by
      apply sum_congr rfl
      intro p _
      rw [integral_const_mul,weighted_integral,perm_border,←mul_assoc,
        show eps p*eps p=1 from by exact_mod_cast Int.isUnit_mul_self p.sign.isUnit,one_mul]
    _=_:=by simp [Fintype.card_perm]
#print axioms actual_border_integral
end AdS5CFT4.Localization.Characteristic
