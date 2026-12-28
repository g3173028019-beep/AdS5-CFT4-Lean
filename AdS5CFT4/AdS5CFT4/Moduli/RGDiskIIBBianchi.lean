import AdS5CFT4.Moduli.RGDiskIIBEinstein
import AdS5CFT4.Moduli.D3MulticenterBianchi
/-! Actual continuous disk five-form closure OFF the disk plane.
The physical H is a C² Cartesian function here, and its own
mixed Hessian trace is zero. Reuse the generic exterior derivative
of the six-form contraction and pullback/d² machinery only. -/
noncomputable section
namespace AdS5CFT4.Moduli.RGWall.Disk.Harmonic
open Matrix Set Real AdS5CFT4.Moduli AdS5CFT4.Moduli.Multi
open scoped BigOperators
abbrev C6:=Fin 6→ℝ
abbrev X:=Multi.X
def Sc(y:C6):ℝ:=y 0^2+y 1^2
def Tc(y:C6):ℝ:=y 2^2+y 3^2+y 4^2+y 5^2
def Nc(a:ℝ)(y:C6):ℝ:=N (a^2) (Sc y) (Tc y)
def Dc(a:ℝ)(y:C6):ℝ:=delta (a^2) (Sc y) (Tc y)
def Hc(L a:ℝ)(y:C6):ℝ:=physH L a (WithLp.toLp 2 y)
def Vc(L a:ℝ)(y:C6):C6:=fun i=>L^4*Hgrad (a^2) (WithLp.toLp 2 y) i
theorem Sc_cont:ContDiff ℝ 2 Sc:=by unfold Sc;fun_prop
theorem Tc_cont:ContDiff ℝ 2 Tc:=by unfold Tc;fun_prop
theorem Dc_smooth {a:ℝ}{y:C6}(ap:0<a)(tp:0<Tc y):ContDiffAt ℝ 2 (Dc a) y:=by
  unfold Dc delta N
  have f:ContDiffAt ℝ 2 (fun z:C6=>(a^2-Sc z-Tc z)^2+4*a^2*Tc z) y:=by unfold Sc Tc;fun_prop
  exact f.sqrt (show (a^2-Sc y-Tc y)^2+4*a^2*Tc y≠0 by positivity)
theorem Hc_smooth {L a:ℝ}{y:C6}(ap:0<a)(tp:0<Tc y):ContDiffAt ℝ 2 (Hc L a) y:=by
  have d:=Dc_smooth ap tp
  have dp:0<Dc a y:=delta_pos (sq_pos_of_pos ap) tp
  have nc:ContDiffAt ℝ 2 (Nc a) y:=by unfold Nc N Sc Tc;fun_prop
  have tc:ContDiffAt ℝ 2 Tc y:=Tc_cont.contDiffAt
  have num:ContDiffAt ℝ 2 (fun z=>1+Nc a z/Dc a z) y:=contDiffAt_const.add (nc.div d dp.ne')
  have den:ContDiffAt ℝ 2 (fun z=>2*a^2*Tc z) y:=contDiffAt_const.mul tc
  have divs:=num.div den (show 2*a^2*Tc y≠0 by positivity)
  exact contDiffAt_const.mul divs
theorem Vc_diff {L a:ℝ}{y:C6}(ap:0<a)(tp:0<Tc y):DifferentiableAt ℝ (Vc L a) y:=by
  apply differentiableAt_pi.mpr;intro i
  have d: DifferentiableAt ℝ (Dc a) y:=(Dc_smooth ap tp).differentiableAt (by norm_num)
  have dp:0<Dc a y:=delta_pos (sq_pos_of_pos ap) tp
  have tc:DifferentiableAt ℝ Tc y:=Tc_cont.contDiffAt.differentiableAt (by norm_num)
  have hc:DifferentiableAt ℝ (Hc 1 a) y:=(Hc_smooth ap tp).differentiableAt (by norm_num)
  have ng:DifferentiableAt ℝ (fun y:C6=>J (a^2) (Sc y) (Tc y)) y:=by unfold J Sc Tc;fun_prop
  by_cases p:plane i
  · change DifferentiableAt ℝ (fun y:C6=>L^4*(2*y i*if plane i then -2/(Dc a y)^3 else HT (a^2) (Sc y) (Tc y))) y
    simp_rw [if_pos p]
    fun_prop (disch:=first|exact pow_ne_zero _ dp.ne'|exact dp.ne'|positivity)
  · change DifferentiableAt ℝ (fun y:C6=>L^4*(2*y i*if plane i then HS (a^2) (Sc y) (Tc y) else HT (a^2) (Sc y) (Tc y))) y
    simp_rw [if_neg p]
    have h:DifferentiableAt ℝ (fun y:C6=>HT (a^2) (Sc y) (Tc y)) y:=by
      have eq:(Hc 1 a)=(fun z:C6=>H (a^2) (Sc z) (Tc z)):=by
        funext z
        unfold Hc physH Hcart
        rw [one_pow,one_mul]
        rfl
      rw [eq] at hc
      unfold HT
      simp_rw [div_eq_mul_inv]
      exact (hc.neg.mul (tc.inv tp.ne')).sub (ng.mul ((tc.mul (d.pow 3)).inv
        (show Tc y*Dc a y^3≠0 from mul_ne_zero tp.ne' (pow_ne_zero 3 dp.ne'))))
    fun_prop
-- The magnetic form is the actual exterior contraction of −∇H with vol₆.
theorem magnetic_closed {L a:ℝ}{y:C6}(ap:0<a)(tp:0<Tc y):extDeriv (magForm (Vc L a)) y=0:=by
  have hd:=Vc_diff (L:=L) ap tp
  apply dmag_closed _ hd
  have e:(∑i:Fin 6,fderiv ℝ (fun z=>Vc L a z i) y (basis6 i))=
      L^4*(∑i:Fin 6,Hhess (a^2) (WithLp.toLp 2 y) i i):=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl;intro i _
    have l:HasDerivAt (fun t:ℝ=>y+t•basis6 i) (basis6 i) 0:=by
      simpa using (((hasDerivAt_id (0:ℝ)).smul_const (basis6 i)).const_add y)
    have di:DifferentiableAt ℝ (fun z=>Vc L a z i) y:=(differentiableAt_apply i (Vc L a y)).comp y hd
    have f:=di.hasFDerivAt.comp_hasDerivAt_of_eq 0 l (by simp)
    have d:HasDerivAt (fun t:ℝ=>L^4*Hgrad (a^2) (line (WithLp.toLp 2 y) i t) i)
        (L^4*Hhess (a^2) (WithLp.toLp 2 y) i i) 0:=
      (gradient_jet (sq_pos_of_pos ap) tp i i).const_mul _
    have eq:(fun t:ℝ=>Vc L a (y+t•basis6 i) i)=fun t=>L^4*Hgrad (a^2) (line (WithLp.toLp 2 y) i t) i:=by
      funext t;unfold Vc;congr 2;ext j;simp [basis6,line,transverseAxis,Pi.single_apply,eq_comm]
    apply f.unique
    change HasDerivAt (fun t=>Vc L a (y+t•basis6 i) i) _ 0
    rw [eq];exact d
  rw [e,actual_hess_trace (sq_pos_of_pos ap) tp,mul_zero]
def potential4(L a:ℝ)(x:X):=(-(Hc L a x.2)⁻¹)•vol4.compContinuousLinearMap world
def magTen(L a:ℝ)(x:X):X [⋀^Fin 5]→L[ℝ] ℝ:=(magForm (Vc L a) x.2).compContinuousLinearMap perp
def RR(L a:ℝ)(x:X):=extDeriv (potential4 L a) x+magTen L a x
theorem true_disk_bianchi {L a:ℝ}{x:X}(lp:0<L)(ap:0<a)(tp:0<Tc x.2):
    extDeriv (RR L a) x=0:=by
  have pos:0<Hc L a x.2:=physH_pos lp ap tp
  have p:ContDiffAt ℝ 2 (potential4 L a) x:=by
    exact (((Hc_smooth ap tp).comp x perp.contDiff.contDiffAt).inv pos.ne').neg.smul contDiffAt_const
  have ed:DifferentiableAt ℝ (extDeriv (potential4 L a)) x:=by
    apply (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ X ℝ).differentiableAt.comp
    exact (p.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero
  have md:DifferentiableAt ℝ (magForm (Vc L a)) x.2:=
    (vol6.curryLeft.differentiableAt.comp x.2 (Vc_diff ap tp)).neg
  let pull:(C6 [⋀^Fin 5]→L[ℝ] ℝ)→L[ℝ] (X [⋀^Fin 5]→L[ℝ] ℝ):=ContinuousAlternatingMap.compContinuousLinearMapCLM perp
  have mten:DifferentiableAt ℝ (magTen L a) x:=pull.differentiableAt.comp x (md.comp x perp.differentiableAt)
  have e:magTen L a=fun x=>(magForm (Vc L a) (perp x)).compContinuousLinearMap (fderiv ℝ perp x):=by
    funext z;rw [perp.fderiv];rfl
  change extDeriv (extDeriv (potential4 L a)+magTen L a) x=0
  rw [extDeriv_add ed mten,extDeriv_extDeriv_apply p (by norm_num),e,
    extDeriv_pullback (f:=(perp:X→C6)) (r:=2) md perp.contDiff.contDiffAt (by norm_num),
    show extDeriv (magForm (Vc L a)) (perp x)=0 from magnetic_closed ap tp]
  ext v;simp
#print axioms Hc_smooth
#print axioms magnetic_closed
#print axioms true_disk_bianchi
end AdS5CFT4.Moduli.RGWall.Disk.Harmonic
