import AdS5CFT4.Moduli.D3EllipsoidSmooth
import AdS5CFT4.Moduli.D3EllipsoidIIB
import AdS5CFT4.Moduli.D3MulticenterBianchi
/-! Actual exterior derivatives of the original electric potential
and magnetic RR flux form in the full confocal Cartesian exterior.
This joins the harmonic cancellation to the previously established
generic D3 exterior-form and self-dual stress machinery. -/
noncomputable section
namespace AdS5CFT4.Moduli.Ellipsoid
open Real Filter Finset Matrix Set Multi
open scoped BigOperators Topology ContDiff
def Hc (L:ℝ)(a:R6)(y:C6):ℝ:=Hcart L a (WithLp.toLp 2 y)
def Vc (L:ℝ)(a:R6)(y:C6):C6:=fun i=>Hc L a y*G a (WithLp.toLp 2 y) i
theorem pC_smooth {a:R6}(an:∀i,0≤a i){y:C6}(hy:Exterior a (WithLp.toLp 2 y))(i:Fin 6):
    ContDiffAt ℝ 2 (fun x:C6=>p a (radiusC a x) i) y:=
  (radiusC_smooth an hy).add contDiffAt_const
theorem zC_smooth {a:R6}(an:∀i,0≤a i){y:C6}(hy:Exterior a (WithLp.toLp 2 y))(i:Fin 6):
    ContDiffAt ℝ 2 (fun x:C6=>z a (WithLp.toLp 2 x) i) y:=by
  change ContDiffAt ℝ 2 (fun x:C6=>x i/p a (radiusC a x) i) y
  have c:ContDiffAt ℝ 2 (fun x:C6=>x i) y:=by fun_prop
  exact c.div (pC_smooth an hy i) (p_pos an (radius_spec hy).1 i).ne'
theorem invPC_smooth {a:R6}(an:∀i,0≤a i){y:C6}(hy:Exterior a (WithLp.toLp 2 y))(i:Fin 6):
    ContDiffAt ℝ 2 (fun x:C6=>invP a (WithLp.toLp 2 x) i) y:=
  (pC_smooth an hy i).inv (p_pos an (radius_spec hy).1 i).ne'
theorem radDC_smooth {a:R6}(an:∀i,0≤a i){y:C6}(hy:Exterior a (WithLp.toLp 2 y)):
    ContDiffAt ℝ 2 (fun x:C6=>radD a (WithLp.toLp 2 x)) y:=by
  simp_rw [radD_sq]
  apply ContDiffAt.sum;intro i _
  exact (zC_smooth an hy i).pow 2
theorem GC_smooth {a:R6}(an:∀i,0≤a i){y:C6}(hy:Exterior a (WithLp.toLp 2 y))(i:Fin 6):
    ContDiffAt ℝ 2 (fun x:C6=>G a (WithLp.toLp 2 x) i) y:=by
  have D:0<radD a (WithLp.toLp 2 y):=radD_pos an hy
  have E:ContDiffAt ℝ 2 (fun x:C6=>momentE a (WithLp.toLp 2 x)) y:=by
    unfold momentE;apply ContDiffAt.sum;intro j _
    exact ((zC_smooth an hy j).pow 2).mul (invPC_smooth an hy j)
  have B:ContDiffAt ℝ 2 (fun x:C6=>momentB a (WithLp.toLp 2 x)) y:=by
    unfold momentB;apply ContDiffAt.sum;intro j _
    exact invPC_smooth an hy j
  have k:ContDiffAt ℝ 2 (fun x:C6=>K a (WithLp.toLp 2 x)) y:=
    (B.neg.div_const 2).add ((contDiffAt_const.mul E).div (radDC_smooth an hy) D.ne')
  have g:ContDiffAt ℝ 2 (fun x:C6=>sGrad a (WithLp.toLp 2 x) i) y:=
    (contDiffAt_const.mul (zC_smooth an hy i)).div (radDC_smooth an hy) D.ne'
  exact g.mul (k.sub (invPC_smooth an hy i))
theorem Hc_smooth {L:ℝ}{a:R6}(an:∀i,0≤a i){y:C6}(hy:Exterior a (WithLp.toLp 2 y)):
    ContDiffAt ℝ 2 (Hc L a) y:=by
  have D:0<radD a (WithLp.toLp 2 y):=radD_pos an hy
  have E:ContDiffAt ℝ 2 (fun x:C6=>∑i:Fin 6,log (p a (radiusC a x) i)) y:=by
    apply ContDiffAt.sum;intro i _
    exact (pC_smooth an hy i).log (p_pos an (radius_spec hy).1 i).ne'
  have h:ContDiffAt ℝ 2 (fun x:C6=>logWarp L a (WithLp.toLp 2 x)) y:=
    (contDiffAt_const.sub (E.div_const 2)).sub ((radDC_smooth an hy).log D.ne')
  exact h.exp
theorem Vc_diff {L:ℝ}{a:R6}(an:∀i,0≤a i){y:C6}(hy:Exterior a (WithLp.toLp 2 y)):
    DifferentiableAt ℝ (Vc L a) y:=by
  apply differentiableAt_pi.mpr;intro i
  exact ((Hc_smooth (L:=L) an hy).mul (GC_smooth an hy i)).differentiableAt (by norm_num)
theorem magnetic_closed {L:ℝ}{a:R6}(an:∀i,0≤a i){y:C6}(hy:Exterior a (WithLp.toLp 2 y)):
    extDeriv (magForm (Vc L a)) y=0:=by
  have hd:=Vc_diff (L:=L) an hy
  apply dmag_closed _ hd
  have e:(∑i:Fin 6,fderiv ℝ (fun z=>Vc L a z i) y (basis6 i))=
      Hc L a y*(∑i:Fin 6,(HessG a (WithLp.toLp 2 y) i i+(G a (WithLp.toLp 2 y) i)^2)):=by
    rw [mul_sum]
    apply sum_congr rfl;intro i _
    have l:HasDerivAt (fun t:ℝ=>y+t•basis6 i) (basis6 i) 0:=by
      simpa using (((hasDerivAt_id (0:ℝ)).smul_const (basis6 i)).const_add y)
    have di:DifferentiableAt ℝ (fun z=>Vc L a z i) y:=(differentiableAt_apply i (Vc L a y)).comp y hd
    have f:=di.hasFDerivAt.comp_hasDerivAt_of_eq 0 l (by simp)
    have eq:(fun t:ℝ=>Vc L a (y+t•basis6 i) i)=
      fun t=>Hcart L a (ray (WithLp.toLp 2 y) i t)*G a (ray (WithLp.toLp 2 y) i t) i:=by
      funext t;have h:(WithLp.toLp 2 (y+t•basis6 i):D3Transverse)=ray (WithLp.toLp 2 y) i t:=by
        ext j;simp [ray,basis6,transverseAxis,Pi.single_apply,eq_comm]
      unfold Vc Hc;rw [h]
    apply f.unique
    change HasDerivAt (fun t=>Vc L a (y+t•basis6 i) i) _ 0
    rw [eq,pow_two]
    exact Hcart_hessian an hy i i
  rw [e,sum_add_distrib,actual_log_harmonic an hy,mul_zero]
def potential4 (L:ℝ)(a:R6)(x:Multi.X):=
    (-(Hc L a x.2)⁻¹)•vol4.compContinuousLinearMap world
def magnetic10 (L:ℝ)(a:R6)(x:Multi.X):Multi.X [⋀^Fin 5]→L[ℝ] ℝ:=
    (magForm (Vc L a) x.2).compContinuousLinearMap perp
def RR (L:ℝ)(a:R6)(x:Multi.X):=extDeriv (potential4 L a) x+magnetic10 L a x
theorem true_D3_ellipsoid_Bianchi {L:ℝ}{a:R6}(an:∀i,0≤a i){x:Multi.X}
    (hy:Exterior a (WithLp.toLp 2 x.2)):
    extDeriv (RR L a) x=0:=by
  have pos:0<Hc L a x.2:=Hcart_pos _ _ _
  have p:ContDiffAt ℝ 2 (potential4 L a) x:=by
    exact (((Hc_smooth an hy).comp x perp.contDiff.contDiffAt).inv pos.ne').neg.smul contDiffAt_const
  have ed:DifferentiableAt ℝ (extDeriv (potential4 L a)) x:=by
    apply (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ Multi.X ℝ).differentiableAt.comp
    exact (p.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero
  have md:DifferentiableAt ℝ (magForm (Vc L a)) x.2:=
    (vol6.curryLeft.differentiableAt.comp x.2 (Vc_diff an hy)).neg
  let pull:(C6 [⋀^Fin 5]→L[ℝ] ℝ)→L[ℝ] (Multi.X [⋀^Fin 5]→L[ℝ] ℝ):=
    ContinuousAlternatingMap.compContinuousLinearMapCLM perp
  have mten:DifferentiableAt ℝ (magnetic10 L a) x:=pull.differentiableAt.comp x (md.comp x perp.differentiableAt)
  have e:magnetic10 L a=fun x=>(magForm (Vc L a) (perp x)).compContinuousLinearMap (fderiv ℝ perp x):=by
    funext z;rw [perp.fderiv];rfl
  change extDeriv (extDeriv (potential4 L a)+magnetic10 L a) x=0
  rw [extDeriv_add ed mten,extDeriv_extDeriv_apply p (by norm_num),e,
    extDeriv_pullback (f:=(perp:Multi.X→C6)) (r:=2) md perp.contDiff.contDiffAt (by norm_num),
    show extDeriv (magForm (Vc L a)) (perp x)=0 from magnetic_closed an hy]
  ext v;simp
#print axioms Hc_smooth
#print axioms magnetic_closed
#print axioms true_D3_ellipsoid_Bianchi
end AdS5CFT4.Moduli.Ellipsoid
