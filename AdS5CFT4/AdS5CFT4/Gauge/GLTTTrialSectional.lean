import AdS5CFT4.Moduli.D3EuclideanRicci
/-! Actual sectional curvatures of the Euclidean five-dimensional
static spherical metric, including the nonholonomic sphere bracket.
The convention is R^a_{b a b}/g_bb, equal to −1/L² in AdS. -/
noncomputable section
namespace AdS5CFT4.Gauge.GLTT
open Real Filter Set
open AdS5CFT4.Moduli.Black AdS5CFT4.Moduli.Black.Ix
open AdS5CFT4.Moduli.Global
open scoped Topology
def sectionRaw(f:ℝ→ℝ)(u:ℝ)(a b:Ix):ℝ:=
  ((if a=r then deriv (fun z=>staticGamma f z a b b) u else 0)-
    (if b=r then deriv (fun z=>staticGamma f z a a b) u else 0)+
    sum5 (fun p=>staticGamma f u a a p*staticGamma f u p b b-
      staticGamma f u a b p*staticGamma f u p a b-
      bracketCoeff p a b*staticGamma f u a p b))/eDiag f u b

theorem section_vr {f d:ℝ→ℝ}{u dd:ℝ}(up:0<u)(fp:0<f u)
    (F:∀t>0,HasDerivAt f (d t) t)(D:HasDerivAt d dd u):
    sectionRaw f u v r= -dd/2:=by
  have ev:(fun z=>staticGamma f z v v r)=ᶠ[𝓝 u](fun z=>d z/(2*f z)):=by
    filter_upwards [eventually_gt_nhds up,(F u up).continuousAt (Ioi_mem_nhds fp)] with z zpos fpos
    exact euclidean_symbols zpos (F z zpos) fpos v v r
  have d0:deriv (fun z=>staticGamma f z v v r) u=(dd*f u-(d u)^2)/(2*(f u)^2):=by
    rw [ev.deriv_eq]
    apply (((D.div ((F u up).const_mul 2) (by positivity))).congr_deriv _).deriv
    field_simp [fp.ne']
  unfold sectionRaw
  simp only [euclidean_symbols up (F u up) fp]
  norm_num [staticSym,eDiag,d0,sum5,Fin.sum_univ_three,bracketCoeff,angular]
  field_simp [up.ne',fp.ne'];ring

theorem section_ra {f d:ℝ→ℝ}{u dd:ℝ}(up:0<u)(fp:0<f u)
    (F:∀t>0,HasDerivAt f (d t) t)(D:HasDerivAt d dd u)(i:Fin 3):
    sectionRaw f u r (x i)= -(d u)/(2*u):=by
  unfold sectionRaw
  rw [show (if r=r then deriv (fun z=>staticGamma f z r (x i) (x i)) u else 0)=
    rPiece u (f u) (d u) dd (x i) by simpa only [if_true] using d_radial_piece up fp F D (x i)]
  simp only [euclidean_symbols up (F u up) fp]
  fin_cases i <;>norm_num [rPiece,staticSym,eDiag,sum5,Fin.sum_univ_three,bracketCoeff,angular,
    AdS4CFT3.OneLoop.Frame.eps] <;>field_simp [up.ne',fp.ne'] <;>ring

theorem section_va {f:ℝ→ℝ}{u d:ℝ}(up:0<u)(fp:0<f u)(F:HasDerivAt f d u)(i:Fin 3):
    sectionRaw f u v (x i)= -d/(2*u):=by
  unfold sectionRaw
  simp only [euclidean_symbols up F fp]
  fin_cases i <;>norm_num [staticSym,eDiag,sum5,Fin.sum_univ_three,bracketCoeff,angular] <;>
    field_simp [up.ne',fp.ne'] <;>ring

theorem section_ang {f:ℝ→ℝ}{u d:ℝ}(up:0<u)(fp:0<f u)(F:HasDerivAt f d u)(i j:Fin 3):
    sectionRaw f u (x i) (x j)=if i=j then 0 else (1-f u)/u^2:=by
  unfold sectionRaw
  simp only [euclidean_symbols up F fp]
  fin_cases i <;>fin_cases j <;>
    norm_num [staticSym,eDiag,sum5,Fin.sum_univ_three,bracketCoeff,angular,
      AdS4CFT3.OneLoop.Frame.eps] <;>field_simp [up.ne',fp.ne'] <;>ring

#print axioms section_vr
#print axioms section_ra
#print axioms section_va
#print axioms section_ang
end AdS5CFT4.Gauge.GLTT
