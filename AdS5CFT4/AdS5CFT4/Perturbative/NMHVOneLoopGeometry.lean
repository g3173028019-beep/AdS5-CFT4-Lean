import AdS5CFT4.Perturbative.NMHVOneLoopRatio
import AdS5CFT4.Perturbative.TwistorSpuriousCrossRatio
import AdS5CFT4.Perturbative.DualHexCollinearGeometry
import Mathlib.Topology.Instances.Matrix
/-! # Joint limits on actual dual polygon families.
The ratio limit theorems are applied to true underlying matrix
configuration limits. At the spurious divisor w=1 follows from the
actual momentum-twistor cofactors; at a physical collinear boundary
u+v=1,w=0 follows from actual null-line affine geometry. No prescribed
trajectory of abstract cross ratios is assumed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.NMHV.Dilog
open Matrix Filter Set AdS5CFT4.Perturbative.Dual AdS5CFT4.Perturbative.Twistor
open scoped Topology
def realHex (p:Polygon 6) (i:Fin 3):ℝ:=(hexU p i).re
theorem interval_limit {α:Type*} {l:Filter α} (p:α→Polygon 6) (q:Polygon 6)
    (H:∀i:ℕ,Tendsto (fun t=>(p t).x i) l (𝓝 (q.x i))) (i j:ℕ):
    Tendsto (fun t=>intervalDet (p t) i j) l (𝓝 (intervalDet q i j)):=by
  have E:Continuous (fun M:Mat=>M.det):=continuous_id.matrix_det
  exact E.continuousAt.tendsto.comp ((H i).sub (H j))
theorem crossRatio_limit {α:Type*} {l:Filter α} (p:α→Polygon 6) (q:Polygon 6)
    (H:∀i:ℕ,Tendsto (fun t=>(p t).x i) l (𝓝 (q.x i))) (a b c d:ℕ)
    (C:intervalDet q a c≠0) (D:intervalDet q b d≠0):
    Tendsto (fun t=>crossRatio (p t) a b c d) l (𝓝 (crossRatio q a b c d)):=
  ((interval_limit p q H a b).mul (interval_limit p q H c d)).div
    ((interval_limit p q H a c).mul (interval_limit p q H b d)) (mul_ne_zero C D)
theorem realHex_limits {α:Type*} {l:Filter α} (p:α→Polygon 6) (q:Polygon 6)
    (H:∀i:ℕ,Tendsto (fun t=>(p t).x i) l (𝓝 (q.x i)))
    (B03:intervalDet q 0 3≠0) (B25:intervalDet q 2 5≠0) (B14:intervalDet q 1 4≠0)
    (i:Fin 3):Tendsto (fun t=>realHex (p t) i) l (𝓝 (realHex q i)):=by
  have B30:intervalDet q 3 0≠0:=(intervalSymm q 3 0) ▸ B03
  have B41:intervalDet q 4 1≠0:=(intervalSymm q 4 1) ▸ B14
  have E:Tendsto (fun t=>hexU (p t) i) l (𝓝 (hexU q i)):=by
    fin_cases i
    · exact crossRatio_limit p q H 0 2 3 5 B03 B25
    · exact crossRatio_limit p q H 1 3 4 0 B14 B30
    · exact crossRatio_limit p q H 2 4 5 1 B25 B41
  exact Complex.continuous_re.continuousAt.tendsto.comp E
theorem actual_oneLoop_collinear_family {α:Type*} {l:Filter α}
    (p:α→Polygon 6) (q:Polygon 6) (H:∀i:ℕ,Tendsto (fun t=>(p t).x i) l (𝓝 (q.x i))) (s:ℂ)
    (Q:q.x 0=s•q.x 5+(1-s)•q.x 1) (Z:intervalDet q 5 1=0)
    (B03:intervalDet q 0 3≠0) (B25:intervalDet q 2 5≠0) (B14:intervalDet q 1 4≠0)
    (A:0<realHex q 0) (B:realHex q 0<1)
    (E:∀ᶠt in l,(realHex (p t) 0∈Ioc 0 1)∧(realHex (p t) 1∈Ioc 0 1)∧(realHex (p t) 2∈Ioc 0 1)):
    Tendsto (fun t=>V1 (realHex (p t) 0) (realHex (p t) 1) (realHex (p t) 2)+
      V1 (realHex (p t) 2) (realHex (p t) 0) (realHex (p t) 1)) l (𝓝 0):=by
  obtain ⟨W,S⟩:=actual_hex_collinear q s Q Z B03 B25 B14
  have L₀:=realHex_limits p q H B03 B25 B14 0
  have L₁:=realHex_limits p q H B03 B25 B14 1
  have L₂:=realHex_limits p q H B03 B25 B14 2
  have F:realHex q 1=1-realHex q 0:=by
    have T:=congrArg Complex.re S
    change realHex q 0+realHex q 1=(1:ℝ) at T
    linarith
  have G:realHex q 2=0:=by unfold realHex;rw [W,Complex.zero_re]
  rw [F] at L₁
  rw [G] at L₂
  exact V1_joint_collinear A B L₀ L₁ L₂ E
theorem actual_oneLoop_spurious_family {α:Type*} {l:Filter α}
    (p:α→Polygon 6) (q:Polygon 6) (H:∀i:ℕ,Tendsto (fun t=>(p t).x i) l (𝓝 (q.x i)))
    (P:(pivot (polygonTw4 q)).det≠0) (Z:gale (polygonTw4 q) 0 2=0)
    (R:isolated02 (polygonTw4 q))
    (A₀:angle (q.u 0) (q.u 1)≠0) (A₁:angle (q.u 1) (q.u 2)≠0)
    (A₃:angle (q.u 3) (q.u 4)≠0) (A₄:angle (q.u 4) (q.u 5)≠0)
    (B03:intervalDet q 0 3≠0) (B25:intervalDet q 2 5≠0) (B14:intervalDet q 1 4≠0)
    (U:0<realHex q 0) (V:0<realHex q 1)
    (E:∀ᶠt in l,0<realHex (p t) 0∧0<realHex (p t) 1∧0<realHex (p t) 2):
    Tendsto (fun t=>V1 (realHex (p t) 0) (realHex (p t) 1) (realHex (p t) 2)-
      V1 (realHex (p t) 2) (realHex (p t) 0) (realHex (p t) 1)) l (𝓝 0):=by
  have B41:intervalDet q 4 1≠0:=by rw [intervalSymm q 4 1];exact B14
  have W:=actual_hex_w_spurious q P Z R A₀ A₁ A₃ A₄ B25 B41
  have F:realHex q 2=1:=by unfold realHex;rw [W,Complex.one_re]
  have L₀:=realHex_limits p q H B03 B25 B14 0
  have L₁:=realHex_limits p q H B03 B25 B14 1
  have L₂:=realHex_limits p q H B03 B25 B14 2
  rw [F] at L₂
  exact V1_joint_spurious U V L₀ L₁ L₂ E
end AdS5CFT4.Perturbative.NMHV.Dilog
#print axioms AdS5CFT4.Perturbative.NMHV.Dilog.actual_oneLoop_collinear_family
#print axioms AdS5CFT4.Perturbative.NMHV.Dilog.actual_oneLoop_spurious_family
