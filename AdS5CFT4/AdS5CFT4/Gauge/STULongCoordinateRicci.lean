import AdS5CFT4.Gauge.STULongCoordinateGeometry
/-! All original 3D coordinate Ricci first variations at arbitrary
coordinate jet, rather than the special normal-frame expansion.
The unconstrained radial metric coefficients and both off-diagonal
Einstein constraint components are retained by exact finite sums. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Finset Real
open scoped BigOperators
def linSecond (J V0:Mat)(d e:J1)(G H:J2)(a i j k:N):ℝ:=
  (∑l:N, (linInvD J V0 d e a i l*(d j l k+d k l j-d l j k)+
    invD J d a i l*(e j l k+e k l j-e l j k)+
    V0 i l*(G a j l k+G a k l j-G a l j k)+
    J i l*(H a j l k+H a k l j-H a l j k)))/2
theorem coord_second_jet(I:ℝ→Mat)(J V0:Mat)(d e:J1)(G H:J2)(a i j k:N)
    (I0:∀i j,I 0 i j=J i j)(IJ:∀i j,HasDerivAt (fun ε=>I ε i j) (V0 i j) 0):
    HasDerivAt (fun ε=>secondChristoffel (I ε) (firstPath d e ε) (secondPath G H ε) a i j k)
      (linSecond J V0 d e G H a i j k) 0:=by
  have C (l:N):HasDerivAt (fun ε=>firstPath d e ε j l k+firstPath d e ε k l j-firstPath d e ε l j k)
      (e j l k+e k l j-e l j k) 0:=
    ((firstPath_jet d e j l k).add (firstPath_jet d e k l j)).sub (firstPath_jet d e l j k)
  have D (l:N):HasDerivAt (fun ε=>secondPath G H ε a j l k+secondPath G H ε a k l j-secondPath G H ε a l j k)
      (H a j l k+H a k l j-H a l j k) 0:=
    ((secondPath_jet G H a j l k).add (secondPath_jet G H a k l j)).sub (secondPath_jet G H a l j k)
  have P (l:N):HasDerivAt (fun ε=> invD (I ε) (firstPath d e ε) a i l*
        (firstPath d e ε j l k+firstPath d e ε k l j-firstPath d e ε l j k))
      (linInvD J V0 d e a i l*(d j l k+d k l j-d l j k)+
        invD J d a i l*(e j l k+e k l j-e l j k)) 0:=by
    apply ((coord_inverseD_jet I J V0 d e a i l I0 IJ).mul (C l)).congr_deriv
    simp [invD,firstPath,I0] <;>ring
  have Q (l:N):HasDerivAt (fun ε=> I ε i l*
        (secondPath G H ε a j l k+secondPath G H ε a k l j-secondPath G H ε a l j k))
      (V0 i l*(G a j l k+G a k l j-G a l j k)+
        J i l*(H a j l k+H a k l j-H a l j k)) 0:=by
    apply ((IJ i l).mul (D l)).congr_deriv
    simp [secondPath,I0] <;>ring
  have E:=(HasDerivAt.fun_sum (u:=Finset.univ) (fun l _=>(P l).add (Q l))).div_const 2
  unfold secondChristoffel linSecond invD at *
  convert E using 1 <;>ring
def linCross(J V0:Mat)(d e:J1)(j k i l:N):ℝ:=
  linearΓ J V0 d e i i l*christoffel J d l j k+
    christoffel J d i i l*linearΓ J V0 d e l j k-
    linearΓ J V0 d e i k l*christoffel J d l j i-
    christoffel J d i k l*linearΓ J V0 d e l j i
def coordLinRic(J V0:Mat)(d e:J1)(G H:J2)(j k:N):ℝ:=
  (∑i:N,(linSecond J V0 d e G H i i j k-linSecond J V0 d e G H k i j i))+
    ∑i:N,∑l:N,linCross J V0 d e j k i l
theorem coord_cross_jet(I:ℝ→Mat)(J V0:Mat)(d e:J1)(j k i l:N)
    (I0:∀i j,I 0 i j=J i j)(IJ:∀i j,HasDerivAt (fun ε=>I ε i j) (V0 i j) 0):
    HasDerivAt (fun ε=>christoffel (I ε) (firstPath d e ε) i i l*christoffel (I ε) (firstPath d e ε) l j k-
      christoffel (I ε) (firstPath d e ε) i k l*christoffel (I ε) (firstPath d e ε) l j i)
      (linCross J V0 d e j k i l) 0:=by
  have C (a b c:N):HasDerivAt (fun ε=>christoffel (I ε) (firstPath d e ε) a b c)
      (linearΓ J V0 d e a b c) 0:=coord_Γ_jet I J V0 d e a b c I0 IJ
  apply (((C i i l).mul (C l j k)).sub ((C i k l).mul (C l j i))).congr_deriv
  simp [christoffel,firstPath,I0,linCross] <;>ring
theorem actual_coord_Ricci(I:ℝ→Mat)(J V0:Mat)(d e:J1)(G H:J2)(j k:N)
    (I0:∀i j,I 0 i j=J i j)(IJ:∀i j,HasDerivAt (fun ε=>I ε i j) (V0 i j) 0):
    HasDerivAt (fun ε=>ric3 (I ε) (firstPath d e ε) (secondPath G H ε) j k)
      (coordLinRic J V0 d e G H j k) 0:=by
  have A (i:N):HasDerivAt (fun ε=>secondChristoffel (I ε) (firstPath d e ε) (secondPath G H ε) i i j k-
      secondChristoffel (I ε) (firstPath d e ε) (secondPath G H ε) k i j i)
      (linSecond J V0 d e G H i i j k-linSecond J V0 d e G H k i j i) 0:=
    (coord_second_jet I J V0 d e G H i i j k I0 IJ).sub (coord_second_jet I J V0 d e G H k i j i I0 IJ)
  have B (i:N):HasDerivAt (fun ε=>∑l:N, (christoffel (I ε) (firstPath d e ε) i i l*christoffel (I ε) (firstPath d e ε) l j k-
      christoffel (I ε) (firstPath d e ε) i k l*christoffel (I ε) (firstPath d e ε) l j i))
      (∑l:N,linCross J V0 d e j k i l) 0:=
    HasDerivAt.fun_sum (fun l _=>coord_cross_jet I J V0 d e j k i l I0 IJ)
  exact (HasDerivAt.fun_sum (u:=Finset.univ) (fun i _=>A i)).add (HasDerivAt.fun_sum (u:=Finset.univ) (fun i _=>B i))
#print axioms actual_coord_Ricci
#print axioms coord_second_jet
end AdS5CFT4.Gauge.STULongDual
