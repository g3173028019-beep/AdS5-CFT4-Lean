import AdS5CFT4.Gauge.STULongGaugeInvariant
/-! Actual infinitesimal coordinate pullback of the original
base metric and scalar fields, before any master variable.
The ordinary Jacobian is δ+ε∂ξ and the base metric moves along
its actual radial coordinate; this proves the Lie rows without
assuming a perturbative gauge transformation ansatz. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Finset
open scoped BigOperators
def pullbackPath(g:ℝ→Mat)(d:J1)(ε:ℝ)(a b:N):ℝ:=
  ∑i:N,∑j:N,(δ i a+ε*d 0 i a)*g ε i j*(δ j b+ε*d 0 j b)
def pullbackJet(g dg:Mat)(d:J1)(a b:N):ℝ:=
  ∑i:N,∑j:N,(d 0 i a*g i j*δ j b+δ i a*dg i j*δ j b+δ i a*g i j*d 0 j b)
theorem actual_pullback_jet(g:ℝ→Mat)(g0 dg:Mat)(d:J1)(a b:N)
    (G:∀i j,g 0 i j=g0 i j)(J:∀i j,HasDerivAt (fun ε=>g ε i j) (dg i j) 0):
    HasDerivAt (fun ε=>pullbackPath g d ε a b) (pullbackJet g0 dg d a b) 0:=by
  have E (i j:N):HasDerivAt (fun ε:ℝ=>(δ i a+ε*d 0 i a)*g ε i j*(δ j b+ε*d 0 j b))
      (d 0 i a*g0 i j*δ j b+δ i a*dg i j*δ j b+δ i a*g0 i j*d 0 j b) 0:=by
    apply (((((hasDerivAt_id' (0:ℝ)).mul_const (d 0 i a)).const_add (δ i a)).mul (J i j)).mul
      (((hasDerivAt_id' (0:ℝ)).mul_const (d 0 j b)).const_add (δ j b))).congr_deriv
    simp [G] <;>ring
  have F (i:N):HasDerivAt (fun ε=>∑j:N,(δ i a+ε*d 0 i a)*g ε i j*(δ j b+ε*d 0 j b))
      (∑j:N,(d 0 i a*g0 i j*δ j b+δ i a*dg i j*δ j b+δ i a*g0 i j*d 0 j b)) 0:=
    HasDerivAt.fun_sum (fun j _=>E i j)
  exact HasDerivAt.fun_sum (fun i _=>F i)
def LieCoeff(M:Base)(B:BgJet)(u:ℂ)(d:CM)(a b:N):ℂ:=
  (diag3 B.A1 B.D1 B.C1 a b:ℂ)*u+
    ∑i:N,((staticG M i b:ℂ)*d a i+(staticG M a i:ℂ)*d b i)
def GaugeJet(s k:ℂ)(V0 D0:DiffeoValue)(a i:N):ℂ:=
  if i=0 then fGrad s k V0.t D0.t a
  else if i=1 then fGrad s k V0.r D0.r a else fGrad s k V0.z D0.z a
theorem actual_lie_slice(M:Base)(B:BgJet)(P:RadialMatter)(s k:ℂ)(V0 D0:DiffeoValue):
    LieCoeff M B V0.r (GaugeJet s k V0 D0) 0 0= -(M.A:ℂ)*(gaugeShift M B P s k V0).tt∧
    LieCoeff M B V0.r (GaugeJet s k V0 D0) 0 2=(gaugeShift M B P s k V0).tz∧
    LieCoeff M B V0.r (GaugeJet s k V0 D0) 2 2=(M.C:ℂ)*(gaugeShift M B P s k V0).zz:=by
  norm_num [LieCoeff,diag3,staticG,GaugeJet,fGrad,gaugeShift,Fin.sum_univ_three]
  push_cast
  refine ⟨?_,?_,?_⟩ <;>field_simp [ofReal_ne_zero.mpr M.Apos.ne',ofReal_ne_zero.mpr M.Cpos.ne'] <;>ring
theorem actual_lie_radial(M:Base)(B:BgJet)(s k:ℂ)(V0 D0:DiffeoValue):
    LieCoeff M B V0.r (GaugeJet s k V0 D0) 1 1=(B.D1:ℂ)*V0.r+2*(M.D:ℂ)*D0.r∧
    LieCoeff M B V0.r (GaugeJet s k V0 D0) 1 0= -(M.A:ℂ)*D0.t+(M.D:ℂ)*s*V0.r∧
    LieCoeff M B V0.r (GaugeJet s k V0 D0) 1 2=(M.C:ℂ)*D0.z+(M.D:ℂ)*Complex.I*k*V0.r:=by
  norm_num [LieCoeff,diag3,staticG,GaugeJet,fGrad,Fin.sum_univ_three]
  refine ⟨?_,?_,?_⟩ <;>ring
theorem radial_gauge_preserved(M:Base)(B:BgJet)(s k:ℂ)(V0 D0:DiffeoValue):
    (LieCoeff M B V0.r (GaugeJet s k V0 D0) 1 1=0∧
     LieCoeff M B V0.r (GaugeJet s k V0 D0) 1 0=0∧
     LieCoeff M B V0.r (GaugeJet s k V0 D0) 1 2=0)↔
    (D0.r= -(B.D1/(2*M.D):ℝ)*V0.r∧D0.t=(M.D/M.A:ℝ)*s*V0.r∧
      D0.z= -(M.D/M.C:ℝ)*Complex.I*k*V0.r):=by
  have E:=actual_lie_radial M B s k V0 D0
  rw [E.1,E.2.1,E.2.2]
  push_cast
  constructor
  · rintro ⟨R,T,Z⟩
    refine ⟨?_,?_,?_⟩
    · field_simp [ofReal_ne_zero.mpr M.Dpos.ne'];linear_combination R
    · field_simp [ofReal_ne_zero.mpr M.Apos.ne'];linear_combination -T
    · field_simp [ofReal_ne_zero.mpr M.Cpos.ne'];linear_combination Z
  · rintro ⟨R,T,Z⟩
    rw [R,T,Z]
    refine ⟨?_,?_,?_⟩ <;>
      field_simp [ofReal_ne_zero.mpr M.Apos.ne',ofReal_ne_zero.mpr M.Cpos.ne',ofReal_ne_zero.mpr M.Dpos.ne'] <;>ring
#print axioms actual_pullback_jet
#print axioms actual_lie_slice
#print axioms radial_gauge_preserved
end AdS5CFT4.Gauge.STULongDual
