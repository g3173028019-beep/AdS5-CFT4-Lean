import AdS5CFT4.Moduli.TenS5ChiralNonroundMixedProfile
import AdS5CFT4.Moduli.TenS5ChiralTTBackreaction
noncomputable section
namespace AdS5CFT4.Moduli.ChiralNonroundMixed
open Finset Real AdS5CFT4.Moduli.ChiralTTGeometry
open AdS5CFT4.Moduli.ChiralTTBackreaction (Krow K metricRead R actual_inverse_read)
open scoped BigOperators
/-- True logarithms of measured metric scale eigenvalues. -/
lemma actual_geom_logs(w c s:ℝ)(hc:0<c)(hs:0<s):log (gTheta w c s)=logTheta w c s ∧ log (gA w c s)=logA w c s ∧ log (gB w c s)=logB w c s:=by
 have P:=D_pos w c s hc hs
 refine ⟨?_,?_,?_⟩
 · rw [actual_theta w c s hc hs,Real.log_sqrt P.le] <;> rfl
 · unfold gA logA logTheta db
   rw [Real.log_div (by positivity) (sqrt_pos.2 P).ne',Real.log_mul (pow_ne_zero 2 hc.ne') (by positivity),Real.log_sqrt P.le]
   simp_rw [Real.log_pow,Real.log_exp];norm_num <;>ring
 · unfold gB logB logTheta da
   rw [Real.log_div (by positivity) (sqrt_pos.2 P).ne',Real.log_mul (pow_ne_zero 2 hs.ne') (by positivity),Real.log_sqrt P.le]
   simp_rw [Real.log_pow,Real.log_exp];norm_num <;>ring
lemma actual_geom_logjets(w c s ell:ℝ)(hc:0<c)(hs:0<s):
 HasDerivAt (fun t:ℝ=>log (gTheta (w+t*ell) c s)) (q w c s ell) 0 ∧
 HasDerivAt (fun t:ℝ=>log (gA (w+t*ell) c s)) (-2*ell-q w c s ell) 0 ∧
 HasDerivAt (fun t:ℝ=>log (gB (w+t*ell) c s)) (2*ell-q w c s ell) 0:=by
 obtain ⟨T,A,B⟩:=actual_logjets w c s ell hc hs
 constructor
 · convert T using 1;funext t;exact (actual_geom_logs (w+t*ell) c s hc hs).1
 · constructor
   · convert A using 1;funext t;exact (actual_geom_logs (w+t*ell) c s hc hs).2.1
   · convert B using 1;funext t;exact (actual_geom_logs (w+t*ell) c s hc hs).2.2
/-- BHS inverse upper block dressed by diagonal D wedge D. Actual
D-scaled Killing row identity and selected Ω=e012−i e345 read. -/
def dk(d y:Vec)(i:Axis)(ab:Axis×Axis):ℝ:=Krow y i ab*d ab.1*d ab.2
lemma actual_dk(d y:Vec)(i:Axis)(ab:Axis×Axis):dk d y i ab=d i*Krow (fun a=>d a*y a) i ab:=by
 rcases ab with ⟨a,b⟩;by_cases h:a=i <;>by_cases k:b=i <;>simp [dk,Krow,K,delta,h,k] <;>ring
def dressedRead(d y:Vec)(i j:Axis):ℝ:=(∑k:Axis,∑a:Fin 2,(∑ab:Axis×Axis,dk d y i ab*R 1 0 ab (k,a))*(∑ab:Axis×Axis,dk d y j ab*R 1 0 ab (k,a)))/2
lemma actual_dressedRead(d y:Vec)(i j:Axis):dressedRead d y i j=d i*d j*S (fun a=>d a*y a) i j/2:=by
 have H (l k:Axis)(a:Fin 2):(∑ab:Axis×Axis,dk d y l ab*R 1 0 ab (k,a))=d l*(∑ab:Axis×Axis,Krow (fun b=>d b*y b) l ab*R 1 0 ab (k,a)):=by simp_rw [actual_dk,mul_assoc,←mul_sum]
 calc _=d i*d j*metricRead 1 0 (fun a=>d a*y a) i j:=by
        unfold dressedRead metricRead;simp_rw [H]
        have E (k:Axis)(a:Fin 2): (d i*(∑ab:Axis×Axis,Krow (fun b=>d b*y b) i ab*R 1 0 ab (k,a)))*(d j*(∑ab:Axis×Axis,Krow (fun b=>d b*y b) j ab*R 1 0 ab (k,a)))=
          d i*d j*((∑ab:Axis×Axis,Krow (fun b=>d b*y b) i ab*R 1 0 ab (k,a))*(∑ab:Axis×Axis,Krow (fun b=>d b*y b) j ab*R 1 0 ab (k,a))):=by ring
        simp_rw [E,←mul_sum];ring
      _=_:=by rw [actual_inverse_read];norm_num <;>ring
def dRep(w:ℝ):Vec:=![da w,da w,da w,db w,db w,db w]
def yRep(c s:ℝ):Vec:=![c,0,0,s,0,0]
def zRep(w c s:ℝ):Vec:=![da w*c,0,0,db w*s,0,0]
lemma actual_zRep(w c s:ℝ):(fun a=>dRep w a*yRep c s a)=zRep w c s:=by funext a;fin_cases a <;>norm_num [dRep,yRep,zRep]
def shape(w c s:ℝ)(i j:Axis):ℝ:=S (zRep w c s) i j/D w c s
lemma actual_shape_axes(w c s:ℝ)(hc:0<c)(hs:0<s):
 shape w c s 1 1=r w c s ∧ shape w c s 2 2=r w c s ∧ shape w c s 4 4=1-r w c s ∧ shape w c s 5 5=1-r w c s:=by
 refine ⟨?_,?_,?_,?_⟩
 · unfold shape r;rw [actual_gram];norm_num [Sread,same,blockSq,zRep,delta] <;> try ring <;> simp
 · unfold shape r;rw [actual_gram];norm_num [Sread,same,blockSq,zRep,delta] <;> try ring <;> simp
 · rw [←actual_other_weight w c s hc hs];unfold shape;rw [actual_gram];norm_num [Sread,same,blockSq,zRep,delta] <;> try ring <;> simp
 · rw [←actual_other_weight w c s hc hs];unfold shape;rw [actual_gram];norm_num [Sread,same,blockSq,zRep,delta] <;> try ring <;> simp
lemma actual_shape_radial_kernel(w c s:ℝ)(j:Axis):shape w c s 0 j=0 ∧ shape w c s 3 j=0:=by
 fin_cases j <;>constructor <;>unfold shape <;>rw [actual_gram] <;>norm_num [Sread,same,blockSq,zRep,delta] <;> try ring <;> simp
/-- Standard actual inverse volume jet Δ_B=√detG gives relative
inverse warp δ Δ_B^{2/3}=tr h/3, and external shift −tr h/3.
In D-normalized tangent frame h=−S/2−tr h I/3. θ is in radial
kernel, A/B twofold eigenvalues r and 1−r. -/
def trace5(v:Fin 3→ℝ):ℝ:=v 0+2*v 1+2*v 2
def shiftRead(r0 tr:ℝ):Fin 3→ℝ:=![-tr/3,-r0/2-tr/3,-(1-r0)/2-tr/3]
def shift(r0:ℝ):Fin 3→ℝ:=![1/8,1/8-r0/2,1/8-(1-r0)/2]
lemma actual_BHS_shift(r0 tr:ℝ)(h:tr=trace5 (shiftRead r0 tr)):tr= -3/8 ∧ shiftRead r0 tr=shift r0 ∧ -tr/3=1/8:=by
 have T:tr= -3/8:=by unfold trace5 shiftRead at h;norm_num at h;linarith
 subst tr;refine ⟨rfl,?_,?_⟩
 · funext i;fin_cases i <;>norm_num [shiftRead,shift] <;>ring
 · norm_num
def velT(w c s ell:ℝ):Fin 3→ℝ:=![q w c s ell,-2*ell-q w c s ell,2*ell-q w c s ell]
def velX(r0 x dx:ℝ):Fin 3→ℝ:=![x*dx/4,x*dx*(1/4-r0),x*dx*(r0-3/4)]
def logShift(r0 x:ℝ)(i:Fin 3):ℝ:=x^2*shift r0 i
lemma actual_Xjet(r0 x dx:ℝ)(i:Fin 3):HasDerivAt (fun t:ℝ=>logShift r0 (x+t*dx) i) (velX r0 x dx i) 0:=by
 unfold logShift;apply (((wjet x dx).fun_pow 2).mul_const (shift r0 i)).congr_deriv
 fin_cases i <;>norm_num [shift,velX] <;>ring
def measuredT(w c s ell:ℝ):Fin 3→ℝ:=![deriv (fun t:ℝ=>log (gTheta (w+t*ell) c s)) 0,deriv (fun t:ℝ=>log (gA (w+t*ell) c s)) 0,deriv (fun t:ℝ=>log (gB (w+t*ell) c s)) 0]
lemma actual_measuredT(w c s ell:ℝ)(hc:0<c)(hs:0<s):measuredT w c s ell=velT w c s ell:=by
 obtain ⟨T,A,B⟩:=actual_geom_logjets w c s ell hc hs
 funext i;fin_cases i <;>norm_num [measuredT,velT,T.deriv,A.deriv,B.deriv]
def measuredX(r0 x dx:ℝ):Fin 3→ℝ:=fun i=>deriv (fun t:ℝ=>logShift r0 (x+t*dx) i) 0
lemma actual_measuredX(r0 x dx:ℝ):measuredX r0 x dx=velX r0 x dx:=funext fun i=>(actual_Xjet r0 x dx i).deriv
#print axioms actual_geom_logjets
#print axioms actual_dressedRead
#print axioms actual_shape_axes
#print axioms actual_BHS_shift
#print axioms actual_Xjet
end AdS5CFT4.Moduli.ChiralNonroundMixed
