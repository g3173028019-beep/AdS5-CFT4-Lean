import AdS5CFT4.Localization.WilsonBoundarySGSource
/-! Actual first/second scaled time derivatives of the two τ
components, including collision and fixed boundary. -/
noncomputable section
open Real
namespace AdS5CFT4.Localization.WilsonBoundarySG

def realT(s x t:ℝ):ℝ:=rt (K s) (u s x t) (w s x t) (z s x)
def realTT(s x t:ℝ):ℝ:=rtt (K s) (u s x t) (w s x t) (z s x)
def imagT(s x t:ℝ):ℝ:=it (u s x t) (w s x t)
def imagTT(s x t:ℝ):ℝ:=itt (u s x t) (w s x t)

lemma uDT(s x t:ℝ):HasDerivAt (u s x) (-u s x t) t:=by
  have H:HasDerivAt (fun v:ℝ=> -x-v) (-1) t:=by simpa using (hasDerivAt_id' t).const_sub (-x)
  have J:=H.exp.div_const (1-s)
  unfold u
  convert J using 1 <;>ring
lemma wDT(s x t:ℝ):HasDerivAt (w s x) (w s x t) t:=by
  have H:HasDerivAt (fun v:ℝ=> -x+v) 1 t:=(hasDerivAt_id' t).const_add (-x)
  have J:=H.exp.div_const (1-s)
  unfold w
  convert J using 1 <;>ring

lemma R_DT(s x t:ℝ):HasDerivAt (realPart s x) (realT s x t) t:=by
  have U:=uDT s x t
  have W:=wDT s x t
  have H:=(((U.mul W).const_mul (vv s)).const_sub 1).sub ((U.add W).const_mul (K s*z s x))
  convert H using 1
  · funext v;unfold realPart r; simp only [Pi.sub_apply,Pi.mul_apply,Pi.add_apply];ring
  · unfold realT rt;ring

lemma R_DTT(s x t:ℝ):HasDerivAt (realT s x) (realTT s x t) t:=by
  have H:=((uDT s x t).sub (wDT s x t)).const_mul (K s*z s x)
  convert H using 1
  · funext v;unfold realT rt;simp only [Pi.sub_apply,Pi.mul_apply] <;>ring
  · unfold realTT rtt;ring

lemma I_DT(s x t:ℝ):HasDerivAt (imagPart s x) (imagT s x t) t:=by
  have U:=uDT s x t
  have W:=wDT s x t
  have H:=((U.add W).add_const (z s x)).sub ((U.mul W).const_mul (vv s*K s^2*z s x))
  convert H using 1
  · funext v;unfold imagPart i;simp only [Pi.sub_apply,Pi.add_apply,Pi.mul_apply];ring
  · unfold imagT it;ring

lemma I_DTT(s x t:ℝ):HasDerivAt (imagT s x) (imagTT s x t) t:=by
  have H:=(wDT s x t).sub (uDT s x t)
  convert H using 1 <;> first | rfl | (unfold imagTT itt;ring)

#print axioms R_DT
#print axioms R_DTT
#print axioms I_DT
#print axioms I_DTT
end AdS5CFT4.Localization.WilsonBoundarySG
