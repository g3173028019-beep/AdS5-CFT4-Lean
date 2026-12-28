import AdS5CFT4.Moduli.GlobalRNAretakisMassive
import AdS5CFT4.Moduli.EqualRHopfRealization
import AdS5CFT4.Moduli.EqualRKKWaveIR

/-! A genuine nonzero neutral degree-2n harmonic on the equal-R Hopf
fiber, at an actual unit point with adapted round tangent frame.
This is not the lowest mixed metric/RR scalar tower. -/
noncomputable section
namespace AdS5CFT4.Moduli.EqualR.HopfWave
open AdS5CFT4.Protected MvPolynomial Complex
open scoped BigOperators

def mixedPoint (c:ℝ):V:=![c,0,c,0,0,0]
def mixedH (c:ℝ):Fin 4→V:=
  ![![c,0,-c,0,0,0],![0,c,0,-c,0,0],![0,0,0,0,1,0],![0,0,0,0,0,1]]

theorem mixed_point_unit {c:ℝ}(hc:2*c^2=1):dot (mixedPoint c) (mixedPoint c)=1:=by
  simp [dot,mixedPoint,Fin.sum_univ_succ]
  nlinarith

def mixedFrame (c:ℝ)(hc:2*c^2=1):AdaptedHorizontal (mixedPoint c) where
  E:=mixedH c
  tangent i:=by fin_cases i <;>norm_num [dot,mixedPoint,mixedH,Fin.sum_univ_succ] <;>ring
  basic i:=by fin_cases i <;>norm_num [eta,dot,complexJ,mixedPoint,mixedH,Fin.sum_univ_succ] <;>ring
  ortho i j:=by fin_cases i <;>fin_cases j <;>norm_num [dot,mixedH,Fin.sum_univ_succ] <;>nlinarith
  pair01:=by funext j;fin_cases j <;>norm_num [complexJ,mixedH]
  pair23:=by funext j;fin_cases j <;>norm_num [complexJ,mixedH]

theorem mixed_real_value (c:ℝ)(n:ℕ):
    evalReal (mixed n n) (mixedPoint c)=((c:ℂ)^n)*((c:ℂ)^n):=by
  simp [evalReal,castV,mixed,mixedPoint,zp,zm]

theorem neutral_separation (L E c:ℝ)(hc:2*c^2=1)(n:ℕ)
    (D:ExternalCurves)(grad:Ten→ℂ):
    tenScalarNormal L E (mixed n n) (mixedPoint c) (mixed_point_unit hc) (mixedFrame c hc) D grad=0 ↔
      D5Normal 0 D=(KKmassSq L (n+n):ℂ)*D.value:=by
  have cn:c≠0:=by intro h;simp [h] at hc
  have Y:evalReal (mixed n n) (mixedPoint c)≠0:=by
    rw [mixed_real_value]
    exact mul_ne_zero (pow_ne_zero _ (ofReal_ne_zero.mpr cn)) (pow_ne_zero _ (ofReal_ne_zero.mpr cn))
  have e:chargeOp (mixed n n)=C ((0:ℝ):ℂ)*mixed n n:=by
    simpa using mixed_charge n n
  exact true_selected_separation L E 0 (mixed n n) (n+n) (mixed_homogeneous n n)
    (mixed_harmonic n n) e (mixedPoint c) (mixed_point_unit hc) (mixedFrame c hc) Y D grad

#print axioms mixed_point_unit
#print axioms mixedFrame
#print axioms mixed_real_value
#print axioms neutral_separation
end AdS5CFT4.Moduli.EqualR.HopfWave
