import AdS5CFT4.Gauge.BlackSingularTide
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
/-! The quaternion screen x1/r,x2/r rotates along the physical
great circle, so its unrotated frame is not parallel. Explicit
sin/cos rotation cancels the genuine non-coordinate connection.
The measured equal transverse curvature is unchanged by this rotation. -/
noncomputable section
namespace AdS5CFT4.Gauge.BlackSingular
open Real AdS5CFT4.Moduli.Black AdS5CFT4.Moduli.Black.Ix
open AdS5CFT4.Moduli.Global
open scoped BigOperators
def basis(u:ℝ)(s:Fin 2)(k:Ix):ℝ:=if k=transverse s then 1/u else 0
def basisD(u b:ℝ)(s:Fin 2)(k:Ix):ℝ:=if k=transverse s then -b/u^2 else 0
def transport(u f df a b c:ℝ)(Y:Ix→ℝ)(k:Ix):ℝ:=
  sum5 (fun i=>sum5 (fun j=>conn u f df k i j*tangent a b c i*Y j))
def actualTransport(F:ℝ→ℝ)(u a b c:ℝ)(Y:Ix→ℝ)(k:Ix):ℝ:=
  sum5 (fun i=>sum5 (fun j=>roundConnection F u k i j*tangent a b c i*Y j))
theorem actual_transport {u:ℝ}(hu:0<u)(μ a b c:ℝ)(Y:Ix→ℝ)(k:Ix):
    actualTransport (F 1 μ) u a b c Y k=transport u (F 1 μ u) (FD 1 μ u) a b c Y k:=by
  unfold actualTransport transport conn
  simp only [round_components hu (dF 1 μ hu)]
theorem basis_jet {ρ:ℝ→ℝ}{u b t:ℝ}(hu:0<u)(h:HasDerivAt ρ b t)(value:ρ t=u)(s:Fin 2)(k:Ix):
    HasDerivAt (fun t=>basis (ρ t) s k) (basisD u b s k) t:=by
  by_cases e:k=transverse s
  · simp only [basis,basisD,e,if_pos]
    have H:ρ t≠0:=value ▸ hu.ne'
    convert (h.fun_inv H) using 1
    · ext s; simp [one_div]
    · rw [value]
  · simp only [basis,basisD,e,if_neg]
    exact hasDerivAt_const _ _
theorem actual_basis_rotation {u:ℝ}(hu:0<u)(f df a b c:ℝ)(k:Ix):
    basisD u b 0 k+transport u f df a b c (basis u 0) k=c*basis u 1 k ∧
    basisD u b 1 k+transport u f df a b c (basis u 1) k= -c*basis u 0 k:=by
  rcases k with (_|_|i)
  all_goals try fin_cases i
  all_goals norm_num [basis,basisD,transport,conn,sum5,Fin.sum_univ_three,transverse,tangent,
      symbols,angular,AdS4CFT3.OneLoop.Frame.eps] <;>try field_simp [hu.ne'] <;>ring
theorem transport_linear(u f df a b c α β:ℝ)(Y Z:Ix→ℝ)(k:Ix):
    transport u f df a b c (fun j=>α*Y j+β*Z j) k=
      α*transport u f df a b c Y k+β*transport u f df a b c Z k:=by
  unfold transport
  simp [sum5,Fin.sum_univ_three]
  ring
def parallel1(u θ:ℝ)(k:Ix):ℝ:=cos θ*basis u 0 k-sin θ*basis u 1 k
def parallel2(u θ:ℝ)(k:Ix):ℝ:=sin θ*basis u 0 k+cos θ*basis u 1 k
def pD1(u θ b c:ℝ)(k:Ix):ℝ:=
  -c*sin θ*basis u 0 k+cos θ*basisD u b 0 k-
    c*cos θ*basis u 1 k-sin θ*basisD u b 1 k
def pD2(u θ b c:ℝ)(k:Ix):ℝ:=
  c*cos θ*basis u 0 k+sin θ*basisD u b 0 k-
    c*sin θ*basis u 1 k+cos θ*basisD u b 1 k
theorem actual_parallel_jets {ρ θ:ℝ→ℝ}{u a b c t:ℝ}(hu:0<u)
    (h:HasDerivAt ρ b t)(V:ρ t=u)(j:HasDerivAt θ c t)(Q:θ t=a)(k:Ix):
    HasDerivAt (fun x=>parallel1 (ρ x) (θ x) k) (pD1 u a b c k) t ∧
    HasDerivAt (fun x=>parallel2 (ρ x) (θ x) k) (pD2 u a b c k) t:=by
  have B0:=basis_jet hu h V 0 k
  have B1:=basis_jet hu h V 1 k
  constructor
  · have D:=(j.cos.mul B0).sub (j.sin.mul B1)
    apply D.congr_deriv
    simp only [V,Q,pD1,neg_mul]
    ring
  · have D:=(j.sin.mul B0).add (j.cos.mul B1)
    apply D.congr_deriv
    simp only [V,Q,pD2,neg_mul]
    ring
theorem actual_parallel_transport {u:ℝ}(hu:0<u)(μ a b c θ:ℝ)(k:Ix):
    pD1 u θ b c k+actualTransport (F 1 μ) u a b c (parallel1 u θ) k=0 ∧
    pD2 u θ b c k+actualTransport (F 1 μ) u a b c (parallel2 u θ) k=0:=by
  rw [actual_transport hu,actual_transport hu]
  obtain ⟨E,G⟩:=actual_basis_rotation hu (F 1 μ u) (FD 1 μ u) a b c k
  unfold pD1 pD2 parallel1 parallel2
  have H:(fun k=>cos θ*basis u 0 k-sin θ*basis u 1 k)=
    fun k=>cos θ*basis u 0 k+(-sin θ)*basis u 1 k:=by funext j;ring
  rw [H,transport_linear,transport_linear]
  constructor
  · linear_combination cos θ*E-sin θ*G
  · linear_combination sin θ*E+cos θ*G

theorem rotation_keeps_tidal(κ θ:ℝ):
    let U:Fin 2→Fin 2→ℝ:=![![cos θ,-sin θ],![sin θ,cos θ]]
    ∀i j:Fin 2,∑s:Fin 2, ∑t:Fin 2,U i s*U j t*(if s=t then κ else 0)=
      (if i=j then κ else 0):=by
  intro U i j
  fin_cases i <;>fin_cases j <;>simp [U,Fin.sum_univ_two] <;>
    nlinarith [congrArg (fun y:ℝ=>κ*y) (sin_sq_add_cos_sq θ)]
#print axioms actual_basis_rotation
#print axioms actual_parallel_jets
#print axioms actual_parallel_transport
#print axioms rotation_keeps_tidal
end AdS5CFT4.Gauge.BlackSingular
