import AdS5CFT4.Gauge.NullAxionProca
import AdS5CFT4.Gauge.MagneticWallGeometry
/-! Independent original four-dimensional Einstein equations of
the genuine reduced z=2 metric, using the actual diagonal-wall
connection/Ricci calculus rather than a prescribed Lifshitz
curvature. The 4d EH KK action is a stated physics input. -/
noncomputable section
namespace AdS5CFT4.Gauge.NullAxion
open Real Matrix
abbrev B:=Fin 3
def ell(L S:ℝ):ℝ:=sqrt (ellSq L S)
theorem ell_pos {L S:ℝ}(hl:0<L)(hs:0<S):0<ell L S:=by unfold ell ellSq;positivity
theorem ell_sq {L S:ℝ}(hl:0<L)(hs:0<S):ell L S^2=S*L^2:=by
  unfold ell ellSq;rw [sq_sqrt (by positivity)]
def properZ(L S r:ℝ):ℝ:=exp (-r/ell L S)
def lowerIndex :Option B→J
  | none=>0
  | some i=>i.succ
def warp(L S r:ℝ)(i:B):ℝ:=g4 L S (properZ L S r) i.succ i.succ
def slope(L S:ℝ)(i:B):ℝ:=(if i=0 then 2 else 1)/ell L S
theorem properZ_jet(L S r:ℝ):
    HasDerivAt (properZ L S) (-properZ L S r/ell L S) r:=by
  unfold properZ
  apply ((hasDerivAt_id' r).neg.div_const (ell L S)).exp.congr_deriv
  simp only [Pi.neg_apply,Pi.div_apply]
  ring
theorem actual_proper_radial {L S r:ℝ}(hl:0<L)(hs:0<S):
    g4 L S (properZ L S r) 0 0*(deriv (properZ L S) r)^2=1:=by
  rw [(properZ_jet L S r).deriv]
  have P:=ell_pos hl hs
  have Z:0<properZ L S r:=exp_pos _
  change S*L^2/(properZ L S r)^2*(-properZ L S r/ell L S)^2=1
  calc
    _=S*L^2/(ell L S)^2:=by field_simp [P.ne',Z.ne'] <;>ring
    _=1:=by rw [ell_sq hl hs];exact div_self (by positivity)
theorem properZ_pow(L S r:ℝ)(n:ℕ):
    properZ L S r^n=exp (-(n:ℝ)*r/ell L S):=by
  unfold properZ
  rw [←exp_nat_mul]
  congr 1
  ring
theorem warp_exp(L S r:ℝ)(i:B):
    warp L S r i=(if i=0 then -L^4/S else S*L^2)*exp (2*slope L S i*r):=by
  fin_cases i
  · change -L^4/(S*properZ L S r^4)=(-L^4/S)*exp (2*(2/ell L S)*r)
    rw [div_mul_eq_div_div,properZ_pow,div_eq_mul_inv,←exp_neg]
    congr 1
    congr 1
    ring
  · change S*L^2/properZ L S r^2=S*L^2*exp (2*(1/ell L S)*r)
    rw [properZ_pow,div_eq_mul_inv,←exp_neg]
    congr 1
    congr 1
    ring
  · change S*L^2/properZ L S r^2=S*L^2*exp (2*(1/ell L S)*r)
    rw [properZ_pow,div_eq_mul_inv,←exp_neg]
    congr 1
    congr 1
    ring
theorem warp_jet(L S r:ℝ)(i:B):
    HasDerivAt (fun t=>warp L S t i) (2*warp L S r i*slope L S i) r:=by
  have U:=((hasDerivAt_exp (2*slope L S i*r)).comp r ((hasDerivAt_id' r).const_mul (2*slope L S i))).const_mul
    (if i=0 then -L^4/S else S*L^2)
  apply (U.congr_deriv (by rw [warp_exp];simp only [Function.comp_apply,mul_one];ring)).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (fun t=>warp_exp L S t i)
def properA(L S r:ℝ)(i:Option B):ℝ:=match i with
  | none=>0
  | some j=>if j=0 then pot L S (properZ L S r) else 0
def properF(L S r:ℝ)(i j:Option B):ℝ:=
  ((if i=none then deriv (fun t=>properA L S t j) r else 0)-
   (if j=none then deriv (fun t=>properA L S t i) r else 0))
theorem actual_proper_pot {L S r:ℝ}(hs:0<S):
    HasDerivAt (fun t=>pot L S (properZ L S t))
      (2*pot L S (properZ L S r)/ell L S) r:=by
  have Z:0<properZ L S r:=exp_pos _
  apply ((actual_pot_jet (L:=L) hs Z).comp r (properZ_jet L S r)).congr_deriv
  unfold pot
  field_simp [hs.ne',Z.ne'] <;>ring
theorem properF_coeff {L S r:ℝ}(hs:0<S)(i j:Option B):
    properF L S r i j=
    2*pot L S (properZ L S r)/ell L S*
      ((if i=none ∧ j=some 0 then 1 else 0)-(if i=some 0 ∧ j=none then 1 else 0)):=by
  cases i <;>cases j
  · simp [properF,properA]
  · rename_i b
    fin_cases b <;>simp [properF,properA,(actual_proper_pot hs).deriv]
  · rename_i a
    fin_cases a <;>simp [properF,properA,(actual_proper_pot hs).deriv]
  · simp [properF]
def properContraction(L S r:ℝ)(i j:Option B):ℝ:=
    ∑a:Option B,properF L S r i a*properF L S r j a/MagneticWall.diag (warp L S r) a
def properE(L S k φ r:ℝ)(i j:Option B):ℝ:=
    S^3/2*(properContraction L S r i j-MagneticWall.grid (warp L S r) i j*
      F2 L S (properZ L S r)/4)+W k φ/2*properA L S r i*properA L S r j+
      V L S k φ/2*MagneticWall.grid (warp L S r) i j
theorem time_warp_nonzero {L S r:ℝ}(hl:0<L)(hs:0<S):warp L S r 0≠0:=by
  have Z:0<properZ L S r:=exp_pos _
  change -L^4/(S*properZ L S r^4)≠0
  exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hl.ne')) (by positivity)
theorem actual_time_potSq {L S r:ℝ}(hl:0<L)(hs:0<S):
    pot L S (properZ L S r)^2=warp L S r 0*(-1/S^3):=by
  have Z:0<properZ L S r:=exp_pos _
  change (-L^2/(S^2*properZ L S r^2))^2=(-L^4/(S*properZ L S r^4))*(-1/S^3)
  field_simp [hs.ne',Z.ne'] <;>ring
theorem actual_time_fieldSq {L S r:ℝ}(hl:0<L)(hs:0<S):
    (2*pot L S (properZ L S r)/ell L S)^2=warp L S r 0*(-4/(S^4*L^2)):=by
  calc
    _=4*pot L S (properZ L S r)^2/(ell L S)^2:=by ring
    _=_:=by
      rw [actual_time_potSq hl hs,ell_sq hl hs]
      field_simp [hl.ne',hs.ne'] <;>ring
theorem actual_properContraction {L S r:ℝ}(hl:0<L)(hs:0<S)(i j:Option B):
    properContraction L S r i j=if i=j ∧ (i=none∨i=some 0) then
      (-4/(S^4*L^2))*MagneticWall.grid (warp L S r) i j else 0:=by
  have G:=time_warp_nonzero (r:=r) hl hs
  have E:=actual_time_fieldSq (r:=r) hl hs
  unfold properContraction
  simp_rw [properF_coeff hs]
  cases i <;>cases j
  · norm_num [Fintype.sum_option,Fin.sum_univ_three,MagneticWall.diag,MagneticWall.grid]
    rw [←pow_two,E,mul_div_cancel_left₀ _ G]
  · rename_i b
    fin_cases b <;>norm_num [Fintype.sum_option,Fin.sum_univ_three,MagneticWall.diag,MagneticWall.grid]
  · rename_i a
    fin_cases a <;>norm_num [Fintype.sum_option,Fin.sum_univ_three,MagneticWall.diag,MagneticWall.grid]
  · rename_i a b
    fin_cases a <;>fin_cases b <;>norm_num [Fintype.sum_option,Fin.sum_univ_three,MagneticWall.diag,MagneticWall.grid]
    rw [←pow_two,E]
    ring
theorem properA_product {L S r:ℝ}(hl:0<L)(hs:0<S)(i j:Option B):
    properA L S r i*properA L S r j=if i=some 0 ∧ j=some 0 then
      MagneticWall.grid (warp L S r) i j*(-1/S^3) else 0:=by
  cases i <;>cases j <;>simp [properA,MagneticWall.grid]
  rename_i a b
  fin_cases a <;>fin_cases b <;>norm_num [MagneticWall.diag]
  rw [←pow_two,actual_time_potSq hl hs]
theorem actual_proper_Ricci {L S r:ℝ}(hl:0<L)(hs:0<S)(i j:Option B):
    MagneticWall.ric (warp L S r) (slope L S) (fun _=>0) i j=
      (if i=none then -6/(S*L^2) else if i=some 0 then -8/(S*L^2) else -4/(S*L^2))*
      MagneticWall.grid (warp L S r) i j:=by
  have P:=ell_pos hl hs
  have H:=ell_sq hl hs
  cases i <;>cases j
  · rw [MagneticWall.ricci_rr]
    norm_num [slope,Fin.sum_univ_three,MagneticWall.grid,MagneticWall.diag]
    calc
      _= -6/(ell L S)^2:=by field_simp [P.ne'] <;>ring
      _=_:=by rw [H]
  · simp [(MagneticWall.ricci_rf (warp L S r) (slope L S) (fun _=>0) _).1,MagneticWall.grid]
  · simp [(MagneticWall.ricci_rf (warp L S r) (slope L S) (fun _=>0) _).2,MagneticWall.grid]
  · rw [MagneticWall.ricci_ff]
    rename_i a b
    have E:(∑i:B,slope L S i)=4/ell L S:=by norm_num [slope,Fin.sum_univ_three];ring
    rw [E]
    by_cases R:a=b
    · subst b
      simp [MagneticWall.grid,MagneticWall.diag,slope]
      split_ifs <;>rw [←H] <;>field_simp [P.ne'] <;>ring
    · simp [R,MagneticWall.grid]
theorem actual_proper_Einstein {L S k φ r:ℝ}(hl:0<L)(hs:0<S)(hS:S^2=sourceQ L k φ)(i j:Option B):
    MagneticWall.ric (warp L S r) (slope L S) (fun _=>0) i j=properE L S k φ r i j:=by
  have Z:0<properZ L S r:=exp_pos _
  have H:=actual_invariants hl hs Z
  have M:W k φ=4*S^2/L^2:=(eq_div_iff (pow_ne_zero _ hl.ne')).mpr (actual_radius_equation hl hs hS)
  have Vv:V L S k φ= -10/(S*L^2):=(physical_mass_and_potential hl hs hS).2
  have A:W k φ/2*properA L S r i*properA L S r j=
      W k φ/2*(properA L S r i*properA L S r j):=by ring
  unfold properE
  rw [actual_proper_Ricci hl hs,actual_properContraction hl hs,A,properA_product hl hs,H.2,M,Vv]
  cases i <;>cases j
  · norm_num [MagneticWall.grid,MagneticWall.diag]
    field_simp [hl.ne',hs.ne'] <;>ring
  · simp [MagneticWall.grid]
  · simp [MagneticWall.grid]
  · rename_i a b
    fin_cases a <;>fin_cases b <;>norm_num [MagneticWall.grid,MagneticWall.diag] <;>
      field_simp [hl.ne',hs.ne'] <;>ring
#print axioms actual_proper_radial
#print axioms warp_jet
#print axioms actual_proper_pot
#print axioms actual_proper_Einstein
end AdS5CFT4.Gauge.NullAxion
