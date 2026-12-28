import AdS5CFT4.Gauge.KIChargedScalarBoundary
import AdS5CFT4.Gauge.KIChargedScalarPhysical
/-! Both scalar KI modes: physical subextremal RN5 charge
A≤5/3 and any real nonzero k. Boundary data in U are exactly
the original field's √u asymptotic coefficient rescaled by
the finite nonzero shape/factor. This is an exclusion theorem
for controlled source-free ingoing modes, not PDE stability. -/
noncomputable section
namespace AdS5CFT4.Gauge.KICharged
open Real Complex Filter Set
open scoped Topology ComplexConjugate
open KIAll.General
theorem no_growth_RN(P:Parameters)(hA:A P≤5/3)(j:Branch){q:ℂ}(hq:0<q.re)
    {U DU:ℝ→ℂ}{V0 Qh Dh:ℂ}(O:Original P j q U DU)
    (F:Tendsto U (𝓝[>] 0) (𝓝 V0))
    (D:Tendsto (fun u:ℝ=>(u:ℂ)*DU u) (𝓝[>] 0) (𝓝 0))
    (Q:Tendsto (EFfield P q U) (𝓝[<] 1) (𝓝 Qh))
    (J:Tendsto (EFderiv P q U DU) (𝓝[<] 1) (𝓝 Dh)):
    ∀u∈exterior,(lift P j u:ℂ)*U u=0:=by
  have E:=actual_canonical P hA j O
  have U0:=no_growth hq E
    (fun u hu=>(canonical_positive P hA j hu).1)
    (fun u hu=>(canonical_positive P hA j hu).2.1)
    (fun u hu=>(canonical_positive P hA j hu).2.2.le)
    (actual_UV_work P j F D) (actual_IR_work P hA j hq Q J)
  intro u hu
  have Z:=congrArg Prod.fst (U0 u hu)
  change U u=0 at Z
  rw [Z,mul_zero]
theorem no_static_RN(P:Parameters)(hA:A P≤5/3)(j:Branch)
    {U DU:ℝ→ℂ}{V0 Qh Dh:ℂ}(O:Original P j 0 U DU)
    (F:Tendsto U (𝓝[>] 0) (𝓝 V0))
    (D:Tendsto (fun u:ℝ=>(u:ℂ)*DU u) (𝓝[>] 0) (𝓝 0))
    (Q:Tendsto U (𝓝[<] 1) (𝓝 Qh))(J:Tendsto DU (𝓝[<] 1) (𝓝 Dh)):
    ∀u∈exterior,(lift P j u:ℂ)*U u=0:=by
  have E:=actual_canonical P hA j O
  have U0:=no_static E
    (fun u hu=>(canonical_positive P hA j hu).1)
    (fun u hu=>(canonical_positive P hA j hu).2.2)
    (actual_UV_work P j F D) (actual_static_IR P hA j Q J)
  intro u hu
  have Z:=congrArg Prod.fst (U0 u hu)
  change U u=0 at Z
  rw [Z,mul_zero]
#print axioms no_growth_RN
#print axioms no_static_RN
end AdS5CFT4.Gauge.KICharged
