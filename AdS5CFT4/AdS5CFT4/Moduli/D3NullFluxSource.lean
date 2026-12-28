import AdS5CFT4.Moduli.D3NullFluxInverse
noncomputable section
namespace AdS5CFT4.Moduli.NullFluxExchange
open Matrix Real Polynomial Finset
open AdS5CFT4.Moduli.D3BornInfeld (Vec dot cross matrix radicand scale actual_DBI_det)
open scoped Matrix BigOperators
/-- Actual determinant derivative, reusable Mathlib first-order
polynomial identity (avoids unrelated 38-module historical closure). -/
lemma detJet(B:Mat):HasDerivAt (fun s:ℝ=>(1+s•B).det) B.trace 0:=by
 let P:ℝ[X]:=(det (1+(X:ℝ[X])•B.map Polynomial.C)).divX.divX
 have H:HasDerivAt (fun s:ℝ=>1+B.trace*s+P.eval s*s^2) B.trace 0:=by
   have t:=((hasDerivAt_id' (0:ℝ)).const_mul B.trace).const_add 1
   have q:HasDerivAt (fun s:ℝ=>P.eval s*s^2) 0 0:=by simpa using (P.hasDerivAt 0).fun_mul ((hasDerivAt_id' (0:ℝ)).fun_pow 2)
   simpa using t.fun_add q
 apply H.congr_of_eventuallyEq;filter_upwards with s;exact Matrix.det_one_add_smul s B
def sourceDBI(T:ℝ)(e b:Vec)(h:Mat)(s:ℝ):ℝ:= -T*sqrt (-(matrix e b+s•h).det)
theorem actual_source_jet(T:ℝ)(e b:Vec)(he:D3BornInfeld.sq e=D3BornInfeld.sq b)(hp:dot e b=0)(h:Mat):
 HasDerivAt (sourceDBI T e b h) (-T/2*((eta-raised e b-stress e b)*h).trace) 0:=by
 have E:(fun s:ℝ=>-(matrix e b+s•h).det)=fun s=>(1+s•(inv e b*h)).det:=by
   funext s
   have H:matrix e b+s•h=matrix e b*(1+s•(inv e b*h)):=by
     rw [Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,←Matrix.mul_assoc,actual_inverse e b he hp,Matrix.one_mul]
   rw [H,Matrix.det_mul,←neg_mul,actual_null_det e b he hp,one_mul]
 have E2:sourceDBI T e b h=fun s=>-T*sqrt ((1+s•(inv e b*h)).det):=by
   funext s;unfold sourceDBI;rw [congrFun E s]
 rw [E2,←actual_inverse_split e b he]
 apply (((detJet (inv e b*h)).sqrt (by simp)).const_mul (-T)).congr_deriv
 simp;ring
/-- Exact null axion and dilaton source absence from actual invariant
determinant after any common Einstein-dilaton field scaling. -/
lemma actual_scaled_null_det(e b:Vec)(he:D3BornInfeld.sq e=D3BornInfeld.sq b)(hp:dot e b=0)(s:ℝ):
 -(matrix (scale s e) (scale s b)).det=1:=by
 rw [actual_DBI_det];unfold radicand D3BornInfeld.D
 have E:D3BornInfeld.sq (scale s b)=s^2*D3BornInfeld.sq b:=by unfold D3BornInfeld.sq dot scale;ring
 have F:D3BornInfeld.sq (scale s e)=s^2*D3BornInfeld.sq e:=by unfold D3BornInfeld.sq dot scale;ring
 have P:dot (scale s e) (scale s b)=s^2*dot e b:=by unfold dot scale;ring
 rw [E,F,P,he,hp];ring
def formPair(e b f c:Vec):ℝ:=∑i:Fin 4,∑j:Fin 4,sig i*sig j*field e b i j*field f c i j
lemma actual_formPair(e b f c:Vec):formPair e b f c=2*(dot b c-dot e f):=by
 norm_num [formPair,sig,field,matrix,eta,Matrix.sub_apply,dot,Fin.sum_univ_four] <;>ring
/-- RR WZ C2∧F is −1/2 times raw Lorentz pairing with *F;
with the common rescaled RR/NS kinetic normalization their actual
form bilinears cancel. Axion self-wedge vanishes on the null branch. -/
def wzWedge(e b f c:Vec):ℝ:=
 field e b 0 1*field f c 2 3+field e b 2 3*field f c 0 1-field e b 0 2*field f c 1 3-field e b 1 3*field f c 0 2+field e b 0 3*field f c 1 2+field e b 1 2*field f c 0 3
lemma actual_wz(e b f c:Vec):wzWedge e b f c= -formPair e b c (-f)/2:=by
 rw [actual_formPair];norm_num [wzWedge,field,matrix,eta,Matrix.sub_apply,dot,Pi.neg_apply] <;>ring
lemma actual_NS_RR_cancel(e b f c:Vec):formPair e b f c+formPair b (-e) c (-f)=0:=by
 rw [actual_formPair,actual_formPair];simp [dot,Pi.neg_apply];ring
lemma actual_axion_zero(e b:Vec)(hp:dot e b=0):wzWedge e b e b=0:=by
 rw [actual_wz,actual_formPair];unfold dot at hp ⊢;simp [Pi.neg_apply];linear_combination (-2)*hp
#print axioms actual_source_jet
#print axioms actual_scaled_null_det
#print axioms actual_wz
#print axioms actual_NS_RR_cancel
end AdS5CFT4.Moduli.NullFluxExchange
