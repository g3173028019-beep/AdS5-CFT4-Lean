import AdS5CFT4.Perturbative.QSCOmegaActualJump
import AdS5CFT4.Perturbative.QSCOmegaAsymptotic
import AdS5CFT4.Perturbative.QSCOmegaChargeQuantization
import AdS5CFT4.Perturbative.QSCOmegaPhysicalPair

/-! Bind the actual Qω density directly to the physical
continued Q fields, reconstructed from the same mixed
Q_{a|i} matrix and the two P^a banks. Genuine coth moment
constants ±I and cut jump, and actual nonzero antisymmetric
moment quantizes the physical phase. The large-u phase
relation itself is the explicit source monodromy input. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Omega
open Complex Real Set Filter Matrix MeasureTheory
open scoped Topology
open AdS5CFT4.Perturbative.QSC.MixedQ (downQ)
set_option backward.isDefEq.respectTransparency false

def cutQ(r:ℝ→Vec4)(C:ℝ→Mat4)(v:ℝ):Vec4:=downQ (r v) (C v)

theorem cutQ_cont(g:ℝ)(r:ℝ→Vec4)(C:ℝ→Mat4)
    (R:∀a,ContinuousOn (fun v=>r v a) (rapiditySegment g))
    (D:∀a i,ContinuousOn (fun v=>C v a i) (rapiditySegment g))(i:Fin 4):
    ContinuousOn (fun v=>cutQ r C v i) (rapiditySegment g):=by
  unfold cutQ downQ
  change ContinuousOn (fun v=> -(∑a:Fin 4,r v a*C v a i)) (rapiditySegment g)
  have E:=fun a:Fin 4=>(R a).mul (D a i)
  convert ((((E 0).add (E 1)).add (E 2)).add (E 3)).neg using 1
  funext v
  simp [Fin.sum_univ_four]

def cutWedge(q qt:ℝ→Vec4)(i j:Fin 4)(v:ℝ):ℂ:=qt v i*q v j-q v i*qt v j

theorem cutWedge_cont(g:ℝ)(q qt:ℝ→Vec4)
    (Q:∀i,ContinuousOn (fun v=>q v i) (rapiditySegment g))
    (T:∀i,ContinuousOn (fun v=>qt v i) (rapiditySegment g))(i j:Fin 4):
    ContinuousOn (cutWedge q qt i j) (rapiditySegment g):=
  ((T i).mul (Q j)).sub ((Q i).mul (T j))

def momentMatrix(g:ℝ)(q qt:ℝ→Vec4):Mat4:=fun i j=>sourceMoment g (cutWedge q qt i j)

theorem wedge_skew(q qt:ℝ→Vec4)(i j:Fin 4)(v:ℝ):
    cutWedge q qt j i v= -cutWedge q qt i j v:=by unfold cutWedge;ring

theorem moment_skew(g:ℝ)(q qt:ℝ→Vec4):(momentMatrix g q qt)ᵀ= -(momentMatrix g q qt):=by
  ext i j
  unfold momentMatrix sourceMoment
  change I/2*(∫v in rapiditySegment g,cutWedge q qt j i v)=
    -(I/2*(∫v in rapiditySegment g,cutWedge q qt i j v))
  simp_rw [wedge_skew q qt i j,integral_neg]
  ring

def actualOmega(g:ℝ)(q qt:ℝ→Vec4)(Z:Mat4)(u:ℂ):Mat4:=
  fun i j=>rawOmega g (cutWedge q qt i j) u+Z i j

theorem actualOmega_jump(g:ℝ)(G:0<g)(q qt:ℝ→Vec4)(Z:Mat4)
    (Q:∀i,ContinuousOn (fun v=>q v i) (rapiditySegment g))
    (T:∀i,ContinuousOn (fun v=>qt v i) (rapiditySegment g))
    (x:ℝ)(X:x∈Ioo (-2*g) (2*g))(i j:Fin 4):
    Tendsto (fun e:ℝ=>actualOmega g q qt Z (lowerBank x e) i j-
      actualOmega g q qt Z (upperBank x e) i j)
      (𝓝[>] 0) (𝓝 (q x i*qt x j-qt x i*q x j)):=by
  have H:=physical_omega_jump g G _ (cutWedge_cont g q qt Q T i j) x X
  have E: -cutWedge q qt i j x=q x i*qt x j-qt x i*q x j:=by unfold cutWedge;ring
  rw [E] at H
  apply H.congr
  intro e
  unfold actualOmega
  ring

theorem actualOmega_asymptotics(g:ℝ)(G:0<g)(q qt:ℝ→Vec4)(Z:Mat4)
    (Q:∀i,ContinuousOn (fun v=>q v i) (rapiditySegment g))
    (T:∀i,ContinuousOn (fun v=>qt v i) (rapiditySegment g))(i j:Fin 4):
    Tendsto (fun t:ℝ=>actualOmega g q qt Z (t:ℂ) i j) atTop (𝓝 (Z i j+momentMatrix g q qt i j)) ∧
    Tendsto (fun t:ℝ=>actualOmega g q qt Z (t:ℂ) i j) atBot (𝓝 (Z i j-momentMatrix g q qt i j)):=
  actual_omega_constants g G _ (cutWedge_cont g q qt Q T i j) (Z i j)

theorem measured_omega_quantizes(g:ℝ)(q qt:ℝ→Vec4)(h:Vec4)(Z:Mat4)
    (P:phaseCondition h (momentMatrix g q qt) Z)(S:Zᵀ= -Z)
    (i j:Fin 4)(N:momentMatrix g q qt i j≠0):∃n:ℤ,h i-h j=(n:ℂ):=
  phase_quantization h _ Z P (moment_skew g q qt) S i j N

theorem measured_omega_zero_mode(g:ℝ)(q qt:ℝ→Vec4)(h:Vec4)(Z:Mat4)
    (P:phaseCondition h (momentMatrix g q qt) Z)(i j:Fin 4)(N:phase (h j)≠1):
    Z i j=I*momentMatrix g q qt i j*Complex.cot ((π:ℂ)*h j):=
  actual_zeroMode (h j) _ _ (P i j) N

#print axioms cutQ_cont
#print axioms actualOmega_jump
#print axioms actualOmega_asymptotics
#print axioms measured_omega_quantizes
#print axioms measured_omega_zero_mode
end AdS5CFT4.Perturbative.QSC.Omega
