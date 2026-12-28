import AdS5CFT4.SUSY.SuperRadialSymbol

/-! Actual analytic derivatives of the four-root factor
and the full paired long-sector differential conjugacy. -/
noncomputable section
namespace AdS5CFT4.SUSY.SuperRadial
open Blocks Filter
open scoped Topology

lemma quad_jet(x a b c:ℂ):Jet (fun t=>c*((t-a)*(t-b))) x (c*(2*x-a-b)) (2*c):=by
 have D(t:ℂ):HasDerivAt (fun t=>c*((t-a)*(t-b))) (c*(2*t-a-b)) t:=by
  apply ((((hasDerivAt_id t).sub_const a).mul ((hasDerivAt_id t).sub_const b)).const_mul c).congr_deriv
  simp only [id_eq];ring
 have E:HasDerivAt (fun t:ℂ=>c*(2*t-a-b)) (2*c) x:=by
  apply (((((hasDerivAt_id x).const_mul 2).sub_const a).sub_const b).const_mul c).congr_deriv
  ring
 exact ⟨D x,E.congr_of_eventuallyEq (Eventually.of_forall (fun t=>(D t).deriv)),Eventually.of_forall (fun t=>(D t).differentiableAt)⟩
lemma ward_x_jet(x y a b:ℂ)(xa:x≠a)(xb:x≠b):
 Jet (fun t=>wardP t y a b) x (wardP x y a b*lp x a b) (wardP x y a b*qp x a b):=by
 have H:=quad_jet x a b ((y-a)*(y-b))
 have E:(fun t=>wardP t y a b)=(fun t=>((y-a)*(y-b))*((t-a)*(t-b))):=by
  funext t;unfold wardP;ring
 have J:((y-a)*(y-b))*(2*x-a-b)=wardP x y a b*lp x a b:=by
  unfold wardP lp
  field_simp [sub_ne_zero.mpr xa,sub_ne_zero.mpr xb];ring
 have K:2*((y-a)*(y-b))=wardP x y a b*qp x a b:=by
  unfold wardP qp
  field_simp [sub_ne_zero.mpr xa,sub_ne_zero.mpr xb] <;>ring
 rw [E,←J,←K];exact H
lemma ward_sym(x y a b:ℂ):wardP y x a b=wardP x y a b:=by unfold wardP;ring
lemma ward_exchange(x y a b:ℂ):wardP a b x y=wardP x y a b:=by unfold wardP;ring
lemma ward_y_jet(x y a b:ℂ)(ya:y≠a)(yb:y≠b):
 Jet (fun t=>wardP x t a b) y (wardP x y a b*lp y a b) (wardP x y a b*qp y a b):=by
 simpa only [ward_sym] using ward_x_jet y x a b ya yb

def physicalPair (a b:ℂ)(F:ℂ→ℂ→ℂ)(x y:ℂ):ℂ:=
 2*halfCasimir 0 0 F x y+fer x a b*deriv (fun t=>F t y) x+fer y a b*deriv (F x) y
lemma physical_pair_symbol(a b:ℂ)(F:ℂ→ℂ→ℂ)(x y:ℂ):
 physicalPair a b F x y=pair x y a b (F x y)
  (deriv (fun t=>F t y) x) (deriv (F x) y)
  (deriv (deriv (fun t=>F t y)) x) (deriv (deriv (F x)) y):=by
 unfold physicalPair pair ordinary halfCasimir;ring
lemma reduced_symbol(F:ℂ→ℂ→ℂ)(x y:ℂ):
 reducedC2 F x y=reduced x y (F x y)
  (deriv (fun t=>F t y) x) (deriv (F x) y)
  (deriv (deriv (fun t=>F t y)) x) (deriv (deriv (F x)) y):=by
 unfold reducedC2 reduced ordinary halfCasimir;ring

theorem pair_transport(a b:ℂ)(F:ℂ→ℂ→ℂ)(x y:ℂ)
 (xa:x≠a)(xb:x≠b)(ya:y≠a)(yb:y≠b)
 (X:AnalyticAt ℂ (fun t=>F t y) x)(Y:AnalyticAt ℂ (F x) y):
 physicalPair a b (fun s t=>wardP s t a b*F s t) x y=
 wardP x y a b*(reducedC2 F x y+scalarShift x y a b*F x y):=by
 have J:=(ward_x_jet x y a b xa xb).mul (analyticJet X)
 have K:=(ward_y_jet x y a b ya yb).mul (analyticJet Y)
 rw [physical_pair_symbol,J.first.deriv,J.second.deriv,K.first.deriv,K.second.deriv,reduced_symbol]
 rw [←normalized_pair x y a b _ _ _ _ _ xa xb ya yb]
 unfold pair ordinary col
 ring

abbrev QuadFun:=ℂ→ℂ→ℂ→ℂ→ℂ
def dressed(F:QuadFun):QuadFun:=fun x y a b=>wardP x y a b*F x y a b
def fullCasimir(F:QuadFun)(x y a b:ℂ):ℂ:=
 physicalPair a b (fun s t=>F s t a b) x y-
 physicalPair x y (fun s t=>F x y s t) a b

theorem full_conjugation(F:QuadFun)(x y a b:ℂ)
 (xy:x≠y)(ab:a≠b)(xa:x≠a)(xb:x≠b)(ya:y≠a)(yb:y≠b)
 (X:AnalyticAt ℂ (fun t=>F t y a b) x)
 (Y:AnalyticAt ℂ (fun t=>F x t a b) y)
 (A:AnalyticAt ℂ (fun t=>F x y t b) a)
 (B:AnalyticAt ℂ (F x y a) b):
 fullCasimir (dressed F) x y a b=
 wardP x y a b*(reducedC2 (fun s t=>F s t a b) x y-
                 reducedC2 (fun s t=>F x y s t) a b):=by
 unfold fullCasimir dressed
 have E:(fun s t=>wardP x y s t*F x y s t)=(fun s t=>wardP s t x y*F x y s t):=by
  funext s t;rw [ward_exchange]
 rw [E,pair_transport a b _ x y xa xb ya yb X Y,
  pair_transport x y _ a b xa.symm ya.symm xb.symm yb.symm A B,
  ward_exchange a b x y,shift_symmetric x y a b xy ab xa xb ya yb]
 ring
#print axioms full_conjugation
end AdS5CFT4.SUSY.SuperRadial
