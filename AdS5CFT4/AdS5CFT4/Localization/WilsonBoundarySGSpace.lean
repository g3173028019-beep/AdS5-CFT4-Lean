import AdS5CFT4.Localization.WilsonBoundarySGSource
/-! Actual first/second spatial derivatives of the stationary
three-soliton τ function (scaled U). -/
noncomputable section
open Real
namespace AdS5CFT4.Localization.WilsonBoundarySG

def realX(s x t:ℝ):ℝ:=rx s (K s) (u s x t) (w s x t) (z s x)
def realXX(s x t:ℝ):ℝ:=rxx s (K s) (u s x t) (w s x t) (z s x)
def imagX(s x t:ℝ):ℝ:=ix s (K s) (u s x t) (w s x t) (z s x)
def imagXX(s x t:ℝ):ℝ:=ixx s (K s) (u s x t) (w s x t) (z s x)

lemma uDX(s x t:ℝ):HasDerivAt (fun y:ℝ=>u s y t) (-u s x t) x:=by
  have H:HasDerivAt (fun y:ℝ=> -y-t) (-1) x:=(hasDerivAt_neg' x).sub_const t
  have J:=H.exp.div_const (1-s)
  unfold u
  convert J using 1 <;>ring
lemma wDX(s x t:ℝ):HasDerivAt (fun y:ℝ=>w s y t) (-w s x t) x:=by
  have H:HasDerivAt (fun y:ℝ=> -y+t) (-1) x:=(hasDerivAt_neg' x).add_const t
  have J:=H.exp.div_const (1-s)
  unfold w
  convert J using 1 <;>ring
lemma zDX(s x:ℝ):HasDerivAt (z s) (-s*z s x) x:=by
  have H:HasDerivAt (fun y:ℝ=> -s*y) (-s) x:=by simpa using (hasDerivAt_id' x).const_mul (-s)
  have J:=H.exp.neg.div_const (K s)
  unfold z
  convert J using 1 <;>ring

lemma R_DX(s x t:ℝ):HasDerivAt (fun y:ℝ=>realPart s y t) (realX s x t) x:=by
  have U:=uDX s x t
  have W:=wDX s x t
  have Z:=zDX s x
  have H:=(((U.mul W).const_mul (vv s)).const_sub 1).sub ((Z.mul (U.add W)).const_mul (K s))
  convert H using 1
  · funext v;unfold realPart r;simp only [Pi.sub_apply,Pi.mul_apply,Pi.add_apply];ring
  · unfold realX rx;simp only [Pi.add_apply,Pi.mul_apply];ring

lemma R_DXX(s x t:ℝ):HasDerivAt (fun y:ℝ=>realX s y t) (realXX s x t) x:=by
  have U:=uDX s x t
  have W:=wDX s x t
  have Z:=zDX s x
  have H:=((U.mul W).const_mul (2*vv s)).add ((Z.mul (U.add W)).const_mul (K s*(1+s)))
  convert H using 1
  · funext v;unfold realX rx;simp only [Pi.add_apply,Pi.mul_apply];ring
  · unfold realXX rxx;simp only [Pi.add_apply,Pi.mul_apply];ring

lemma I_DX(s x t:ℝ):HasDerivAt (fun y:ℝ=>imagPart s y t) (imagX s x t) x:=by
  have U:=uDX s x t
  have W:=wDX s x t
  have Z:=zDX s x
  have H:=((U.add W).add Z).sub (((U.mul W).mul Z).const_mul (vv s*K s^2))
  convert H using 1
  · funext v;unfold imagPart i;simp only [Pi.sub_apply,Pi.add_apply,Pi.mul_apply];ring
  · unfold imagX ix;simp only [Pi.add_apply,Pi.mul_apply];ring

lemma I_DXX(s x t:ℝ):HasDerivAt (fun y:ℝ=>imagX s y t) (imagXX s x t) x:=by
  have U:=uDX s x t
  have W:=wDX s x t
  have Z:=zDX s x
  have H:=((U.add W).neg.sub (Z.const_mul s)).add (((U.mul W).mul Z).const_mul (vv s*K s^2*(2+s)))
  convert H using 1
  · funext v;unfold imagX ix;simp only [Pi.sub_apply,Pi.add_apply,Pi.mul_apply,Pi.neg_apply];ring
  · unfold imagXX ixx;simp only [Pi.add_apply,Pi.mul_apply];ring

#print axioms R_DX
#print axioms R_DXX
#print axioms I_DX
#print axioms I_DXX
end AdS5CFT4.Localization.WilsonBoundarySG
