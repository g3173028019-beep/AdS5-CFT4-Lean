import AdS5CFT4.Moduli.TenRTWarpedMinor
import AdS5CFT4.Moduli.D3Newton
/-! True area of an angle-independent wrapped graph in the gauge-free
warped scalar-matrix uplift. The external 3-dimensional induced
Gram is arbitrary (e.g. a nontrivial Coulomb wall), so this is not
the same round-product volume calculation. The three external and
five internal dimensions cancel the measured Δ dependence. -/
noncomputable section
namespace AdS5CFT4.Moduli.TenRT.Warped
open Matrix Real Finset
open scoped Matrix BigOperators

abbrev Gram3:=Matrix (Fin 3) (Fin 3) ℝ
def liftGram {n:ℕ}(g:Gram3)(K:Matrix (Fin n) (Fin n) ℝ)(Δ L:ℝ):Matrix (Fin 3 ⊕ Fin n) (Fin 3 ⊕ Fin n) ℝ:=
  Matrix.fromBlocks (sqrt Δ • g) 0 0 ((L^2/sqrt Δ) • K)

/-- Literal gauge-free warped metric has no angular/external cross
component for a wrapped immersion with no Ω-dependent exterior
position. The induced external tangent Gram is multiplied by √Δ,
and the original internal tangent Gram by L²/√Δ. -/
theorem lift_blocks {n:ℕ}(g:Gram3)(K:Matrix (Fin n) (Fin n) ℝ)(Δ L:ℝ):
    (∀i j:Fin 3,liftGram g K Δ L (.inl i) (.inl j)=sqrt Δ*g i j) ∧
    (∀i j:Fin n,liftGram g K Δ L (.inr i) (.inr j)=(L^2/sqrt Δ)*K i j) ∧
    (∀(i:Fin 3)(j:Fin n),liftGram g K Δ L (.inl i) (.inr j)=0 ∧
      liftGram g K Δ L (.inr j) (.inl i)=0):=by
  simp [liftGram]

theorem measured_det_generic {n:ℕ}(g:Gram3)(K:Matrix (Fin n) (Fin n) ℝ)
    (Δ L:ℝ)(hK:K.det=Δ):
    (liftGram g K Δ L).det=(sqrt Δ)^3*(L^2/sqrt Δ)^n*Δ*g.det:=by
  unfold liftGram
  rw [Matrix.det_fromBlocks_zero₁₂,Matrix.det_smul,Matrix.det_smul,hK]
  simp only [Fintype.card_fin]
  ring

theorem measured_det_five (g:Gram3)(K:Matrix (Fin 5) (Fin 5) ℝ)
    {Δ:ℝ}(D:0<Δ)(L:ℝ)(hK:K.det=Δ):
    (liftGram g K Δ L).det=L^10*g.det:=by
  rw [measured_det_generic g K Δ L hK]
  have s:sqrt Δ≠0:=(sqrt_pos.mpr D).ne'
  field_simp [s]
  rw [sq_sqrt D.le]
  ring

theorem measured_area_five (g:Gram3)(K:Matrix (Fin 5) (Fin 5) ℝ)
    {Δ L:ℝ}(D:0<Δ)(Lp:0<L)(hK:K.det=Δ):
    sqrt (liftGram g K Δ L).det=L^5*sqrt g.det:=by
  rw [measured_det_five g K D L hK,sqrt_mul (by positivity:0≤L^10),show L^10=(L^5)^2 by ring,sqrt_sq (by positivity)]

/-- This generic formula binds the true internal frame metric
cofactor to the actual warped lift. n=5 has no remaining Δ factor. -/
theorem actual_lift_generic {n:ℕ}(g:Gram3)(T O:Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (L:ℝ)(hT:T.det=1)(hO:Oᵀ*O=1):
    (liftGram g (fiber T O) (delta T O) L).det=
      (sqrt (delta T O))^3*(L^2/sqrt (delta T O))^n*delta T O*g.det:=
  measured_det_generic g (fiber T O) (delta T O) L (fiber_det T O hT hO)

theorem actual_lift5 (g:Gram3)(T O:Matrix (Fin (5+1)) (Fin (5+1)) ℝ)
    {L:ℝ}(Lp:0<L)(D:0<delta T O)(hT:T.det=1)(hO:Oᵀ*O=1):
    sqrt (liftGram g (fiber T O) (delta T O) L).det=L^5*sqrt g.det:=
  measured_area_five g (fiber T O) D Lp (fiber_det T O hT hO)

#print axioms measured_det_five
#print axioms actual_lift_generic
#print axioms actual_lift5
end AdS5CFT4.Moduli.TenRT.Warped
