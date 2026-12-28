import AdS5CFT4.Gauge.STULongLinearGeometry
import AdS5CFT4.Gauge.STULongLinearEinstein
import AdS5CFT4.Gauge.STULongCoupledMatter
/-! Actual local linearized Einstein equations in the physical
longitudinal 3D representation. The true coordinate metric inverse
and all first/second jets remain input variables of the problem,
not a presumed diagonal or decoupled master system. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Set Filter
open scoped Topology
def trueEinsteinResidual(P:Background)(V0:LinearPert)(I:ℝ→Mat)(d:J1)(G H:J2)
    (ε:ℝ)(j k:N):ℝ:=
  ric3 (I ε) (fun a b c=>ε*d a b c) (fun a b c e=>G a b c e+ε*H a b c e) j k-
    Stress P V0 ε j k
def linearEinsteinResidual(P:Background)(V0:LinearPert)(d:J1)(G H:J2)(j k:N):ℝ:=
  linearRic V0.h G H j k-δStress P V0 j k
theorem actual_Einstein_linearization(P:Background)(V0:LinearPert)(I:ℝ→Mat)(ID:Mat)(d:J1)(G H:J2)(j k:N)
    (I0:∀i j,I 0 i j=ηg i j)
    (IJ:∀i j,HasDerivAt (fun ε=>I ε i j) (ID i j) 0)
    (inv:∀i j,(fun ε:ℝ=>∑k:N,(ηg i k+ε*V0.h i k)*I ε k j)=ᶠ[𝓝 0](fun _=>δ i j)):
    HasDerivAt (fun ε=>trueEinsteinResidual P V0 I d G H ε j k)
      (linearEinsteinResidual P V0 d G H j k) 0:=by
  have E:=inverse_var V0.h I ID I0 IJ inv
  have J(i j:N):HasDerivAt (fun ε=>I ε i j) (invVar V0.h i j) 0:=by
    rw [←E i j];exact IJ i j
  exact (actual_linear_Ricci I V0.h d G H j k I0 J).sub (actual_δStress P V0 j k)
theorem original_linear_rows_iff(P:Background)(V0:LinearPert)(I:ℝ→Mat)(ID:Mat)(d:J1)(G H:J2)
    (I0:∀i j,I 0 i j=ηg i j)(IJ:∀i j,HasDerivAt (fun ε=>I ε i j) (ID i j) 0)
    (inv:∀i j,(fun ε:ℝ=>∑k:N,(ηg i k+ε*V0.h i k)*I ε k j)=ᶠ[𝓝 0](fun _=>δ i j)):
    (∀j k,deriv (fun ε=>trueEinsteinResidual P V0 I d G H ε j k) 0=0)↔
    ∀j k,linearEinsteinResidual P V0 d G H j k=0:=by
  simp_rw [(actual_Einstein_linearization P V0 I ID d G H _ _ I0 IJ inv).deriv]
#print axioms original_linear_rows_iff
end AdS5CFT4.Gauge.STULongDual
