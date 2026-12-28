import AdS5CFT4.Localization.CurvatureContourRaw
import Mathlib.Topology.ContinuousMap.Algebra
/-! Ring-valued realization of the normalized contour polynomial on
the exact parameter subtype: the only inverses are supplied as
continuous inputs. Evaluation of a genuine ContinuousMap ring
polynomial gives the original pointwise source. -/
noncomputable section
open Complex Real Set
namespace AdS5CFT4.Localization.CurvatureContour

def polyRegular {R:Type*} [CommRing R] (ii iPi g x y U V iB1 Hz Hy Sz Sy Tz Ty:R):R:=
  g^2*(-8*ii*Hz*U*V*x^2*Sy*iB1^2)
  +g^4*Sy^2*(32*ii*x*y*U*V*iB1^2)
  +Hy^2*(16*ii*x*y*U*V*iB1^2)
  +Hy*(-8*ii*x*Hz*U*V*y*iB1^2-8*ii*U*V*Tz*y*iB1^2
      -g^2*(32*ii*x*y*U*V*iB1^2)*Sy)
  +g^4*Sz*Sy*(16*ii*U*V*iB1^2-16*ii*y^2*U*V*iB1^2)
  +g^2*Sy*(8*ii*x*U*V*iB1-Tz*(16*ii*U*V*iB1^2)+Ty*(16*ii*x*U*V*iB1^2))

def polyPoleX {R:Type*} [CommRing R] (ii iPi g x y U V iB1 B2 Hy Sz Sy Tz Ty:R):R:=
  g^4*Sy^2*(8*ii*x*y*B2*U*V*iPi*iB1^3)
  +Hy^2*(4*ii*x*y*B2*U*V*iPi*iB1^3)
  +Hy*(4*ii*x*U*V*y^2*iB1-g^2*(8*ii*x*y*B2*U*V*iPi*iB1^3)*Sy)
  +Ty*(8*ii*x*y*U*V*iB1)
  -g^2*Sz*(4*ii*x*B2*U*V*Ty*iPi*iB1^3)
  +g^2*Sy*(8*ii*x*U*V*y^2*iB1-8*ii*x*U*V*iB1
      -Tz*(4*ii*x*B2*U*V*iPi*iB1^3)
      +Ty*(4*ii*x*B2*U*V*iPi*iB1^3))

def polyPoleY {R:Type*} [CommRing R] (ii iPi g x y U V iB1 B2 Hy Sy Ty:R):R:=
  -g^4*Sy^2*(8*ii*x*y*B2*U*V*iPi*iB1^3)
  -Hy*(16*ii*x*U*V*iB1)
  -Ty*(8*ii*x*y*U*V*iB1)
  +g^2*Sy*(32*ii*x*U*V*iB1)

variable {α:Type*} [TopologicalSpace α] {s:Set α}
variable {g x y U V B1 B2 Hz Hy Sz Sy Tz Ty:α→ℂ}

private def cms(f:α→ℂ)(h:ContinuousOn f s):ContinuousMap s ℂ:=⟨fun p=>f p.val,h.restrict⟩
private def cconst(c:ℂ):ContinuousMap s ℂ:=ContinuousMap.const _ c

lemma regular_cont_inputs
    (G:ContinuousOn g s)
    (X:ContinuousOn x s)
    (Y:ContinuousOn y s)
    (CU:ContinuousOn U s)
    (CV:ContinuousOn V s)
    (B:ContinuousOn (fun p=>(B1 p)⁻¹) s)
    (Hx:ContinuousOn Hz s)
    (Hy0:ContinuousOn Hy s)
    (Sx:ContinuousOn Sz s)
    (Sy0:ContinuousOn Sy s)
    (Tx:ContinuousOn Tz s)
    (Ty0:ContinuousOn Ty s) :
    ContinuousOn (fun p=>normRegular (g p) (x p) (y p) (U p) (V p) (B1 p) (Hz p) (Hy p) (Sz p) (Sy p) (Tz p) (Ty p)) s:=by
  rw [continuousOn_iff_continuous_restrict]
  let M : ContinuousMap s ℂ:=polyRegular (cconst I) (cconst ((Real.pi:ℂ)⁻¹))
    (cms g G) (cms x X) (cms y Y) (cms U CU)
    (cms V CV) (cms (fun p=>(B1 p)⁻¹) B) (cms Hz Hx) (cms Hy Hy0)
    (cms Sz Sx) (cms Sy Sy0) (cms Tz Tx) (cms Ty Ty0)
  apply M.continuous.congr
  intro p
  change polyRegular (R:=ℂ) I ((Real.pi:ℂ)⁻¹) (g p.val) (x p.val) (y p.val) (U p.val) (V p.val) (B1 p.val)⁻¹ (Hz p.val) (Hy p.val) (Sz p.val) (Sy p.val) (Tz p.val) (Ty p.val) = normRegular (g p.val) (x p.val) (y p.val) (U p.val) (V p.val) (B1 p.val) (Hz p.val) (Hy p.val) (Sz p.val) (Sy p.val) (Tz p.val) (Ty p.val)
  unfold polyRegular normRegular
  simp only [div_eq_mul_inv,mul_inv_rev,←inv_pow] <;>ring

lemma poleX_cont_inputs
    (G:ContinuousOn g s)
    (X:ContinuousOn x s)
    (Y:ContinuousOn y s)
    (CU:ContinuousOn U s)
    (CV:ContinuousOn V s)
    (B:ContinuousOn (fun p=>(B1 p)⁻¹) s)
    (B2c:ContinuousOn B2 s)
    (Hy0:ContinuousOn Hy s)
    (Sx:ContinuousOn Sz s)
    (Sy0:ContinuousOn Sy s)
    (Tx:ContinuousOn Tz s)
    (Ty0:ContinuousOn Ty s) :
    ContinuousOn (fun p=>normPoleX (g p) (x p) (y p) (U p) (V p) (B1 p) (B2 p) (Hy p) (Sz p) (Sy p) (Tz p) (Ty p)) s:=by
  rw [continuousOn_iff_continuous_restrict]
  let M : ContinuousMap s ℂ:=polyPoleX (cconst I) (cconst ((Real.pi:ℂ)⁻¹))
    (cms g G) (cms x X) (cms y Y) (cms U CU)
    (cms V CV) (cms (fun p=>(B1 p)⁻¹) B) (cms B2 B2c) (cms Hy Hy0)
    (cms Sz Sx) (cms Sy Sy0) (cms Tz Tx) (cms Ty Ty0)
  apply M.continuous.congr
  intro p
  change polyPoleX (R:=ℂ) I ((Real.pi:ℂ)⁻¹) (g p.val) (x p.val) (y p.val) (U p.val) (V p.val) (B1 p.val)⁻¹ (B2 p.val) (Hy p.val) (Sz p.val) (Sy p.val) (Tz p.val) (Ty p.val) = normPoleX (g p.val) (x p.val) (y p.val) (U p.val) (V p.val) (B1 p.val) (B2 p.val) (Hy p.val) (Sz p.val) (Sy p.val) (Tz p.val) (Ty p.val)
  unfold polyPoleX normPoleX
  simp only [div_eq_mul_inv,mul_inv_rev,←inv_pow] <;>ring

lemma poleY_cont_inputs
    (G:ContinuousOn g s)
    (X:ContinuousOn x s)
    (Y:ContinuousOn y s)
    (CU:ContinuousOn U s)
    (CV:ContinuousOn V s)
    (B:ContinuousOn (fun p=>(B1 p)⁻¹) s)
    (B2c:ContinuousOn B2 s)
    (Hy0:ContinuousOn Hy s)
    (Sy0:ContinuousOn Sy s)
    (Ty0:ContinuousOn Ty s) :
    ContinuousOn (fun p=>normPoleY (g p) (x p) (y p) (U p) (V p) (B1 p) (B2 p) (Hy p) (Sy p) (Ty p)) s:=by
  rw [continuousOn_iff_continuous_restrict]
  let M : ContinuousMap s ℂ:=polyPoleY (cconst I) (cconst ((Real.pi:ℂ)⁻¹))
    (cms g G) (cms x X) (cms y Y) (cms U CU)
    (cms V CV) (cms (fun p=>(B1 p)⁻¹) B) (cms B2 B2c) (cms Hy Hy0)
    (cms Sy Sy0) (cms Ty Ty0)
  apply M.continuous.congr
  intro p
  change polyPoleY (R:=ℂ) I ((Real.pi:ℂ)⁻¹) (g p.val) (x p.val) (y p.val) (U p.val) (V p.val) (B1 p.val)⁻¹ (B2 p.val) (Hy p.val) (Sy p.val) (Ty p.val) = normPoleY (g p.val) (x p.val) (y p.val) (U p.val) (V p.val) (B1 p.val) (B2 p.val) (Hy p.val) (Sy p.val) (Ty p.val)
  unfold polyPoleY normPoleY
  simp only [div_eq_mul_inv,mul_inv_rev,←inv_pow] <;>ring

#print axioms regular_cont_inputs
#print axioms poleX_cont_inputs
#print axioms poleY_cont_inputs
end AdS5CFT4.Localization.CurvatureContour
