import AdS5CFT4.Localization.SurfacePairingGraph
import AdS5CFT4.Localization.SurfacePairingOrbits
import AdS5CFT4.Localization.SurfaceWishartPhysicalPlanar
/-! Actual fixed-degree arbitrary-Levi planar moment.
For each orientation-reversing involution the number of independent
color vertices is ≤k+1. Every assignment of block labels on those
vertices has exact cardinality the product of actual block sizes.
Thus along moving rank fractions the unique surviving powers are
exactly the graphs with k+1 vertices, including their full label
weights. No analytic large-N approximation of the matrix law. -/
noncomputable section
open Real Finset Filter
open scoped Classical Topology
namespace AdS5CFT4.Localization.SurfacePairing
open AdS5CFT4.Protected.ColorLoops
open SurfaceWishart (rowPerm physicalScale scale_square)

def graphLimit{L:Type*}[Fintype L](k:ℕ)(ρ:L→ℝ):ℝ:=
  ∑p:Pairing (2*k),if Fintype.card (Vertex p)=k+1 then
    ∑a:Vertex p→L,if admissible p a then ∏v:Vertex p,ρ (a v) else 0 else 0

lemma product_limit{L V:Type*}[Fintype V](size:ℕ→L→ℕ)(ρ:L→ℝ)
    (H:∀l,Tendsto (fun N:ℕ↦(size N l:ℝ)/N) atTop (𝓝 (ρ l)))(a:V→L){d:ℕ}(D:Fintype.card V≤d):
    Tendsto (fun N:ℕ↦(∏v:V,(size N (a v):ℝ))/(N:ℝ)^d) atTop
      (𝓝 (if Fintype.card V=d then ∏v:V,ρ (a v) else 0)):=by
  let c:=Fintype.card V
  have A:=tendsto_finsetProd (univ:Finset V) (fun v _↦H (a v))
  have T:Tendsto (fun N:ℕ↦((N:ℝ)⁻¹)^(d-c)) atTop (𝓝 (if c=d then 1 else 0)):=by
    have X:= (tendsto_inv_atTop_nhds_zero_nat (𝕜:=ℝ)).pow (d-c)
    by_cases E:c=d
    · simpa [E] using X
    · have F:d-c≠0:=by omega
      simpa [E,F] using X
  have B:=A.mul T
  have E:(∏v:V,ρ (a v))*(if c=d then (1:ℝ) else 0)=if c=d then ∏v:V,ρ (a v) else 0:=by split_ifs <;>ring
  rw [E] at B
  apply B.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N N0
  have Z:(N:ℝ)≠0:=by exact_mod_cast N0.ne'
  change (∏v:V,(size N (a v):ℝ)/N)*((N:ℝ)⁻¹)^(d-c)=_
  rw [prod_div_distrib,prod_const,card_univ,inv_pow,show d=c+(d-c) by omega,pow_add]
  rw [Nat.add_sub_cancel_left]
  field_simp [Z]
  rfl

theorem graph_poly_limit{L:Type*}[Fintype L](size:ℕ→L→ℕ)(ρ:L→ℝ)
    (H:∀l,Tendsto (fun N:ℕ↦(size N l:ℝ)/N) atTop (𝓝 (ρ l))){k:ℕ}(K:0<k):
    Tendsto (fun N:ℕ↦(∑p:Pairing (2*k),(graphPoly (size N) p:ℝ))/(N:ℝ)^(k+1))
      atTop (𝓝 (graphLimit k ρ)):=by
  have P(p:Pairing (2*k)):Fintype.card (Vertex p)≤k+1:=even_bound K p
  have A(p:Pairing (2*k))(a:Vertex p→L):
      Tendsto (fun N:ℕ↦(if admissible p a then ∏v:Vertex p,(size N (a v):ℝ) else 0)/(N:ℝ)^(k+1))
        atTop (𝓝 (if Fintype.card (Vertex p)=k+1 then if admissible p a then ∏v:Vertex p,ρ (a v) else 0 else 0)):=by
    by_cases E:admissible p a
    · simpa [E] using product_limit size ρ H a (P p)
    · simp [E]
  have B(p:Pairing (2*k)):
      Tendsto (fun N:ℕ↦(graphPoly (size N) p:ℝ)/(N:ℝ)^(k+1)) atTop
        (𝓝 (if Fintype.card (Vertex p)=k+1 then ∑a:Vertex p→L,if admissible p a then ∏v:Vertex p,ρ (a v) else 0 else 0)):=by
    have C:=tendsto_finsetSum (univ:Finset (Vertex p→L)) (fun a _↦A p a)
    by_cases E:Fintype.card (Vertex p)=k+1
    · simpa [E,graphPoly,Finset.sum_div] using C
    · simpa [E,graphPoly,Finset.sum_div] using C
  simpa [graphLimit,Finset.sum_div] using tendsto_finsetSum (univ:Finset (Pairing (2*k))) (fun p _↦B p)

def generalPhysical{L:Type*}[Fintype L][DecidableEq L](b:(N:ℕ)→Fin N→L)(k N:ℕ)(lam:ℝ):ℝ:=
  (generalMoment (q:=2*k) (b N) (physicalScale lam N)).re/N

theorem actual_physical_planar{L:Type*}[Fintype L][DecidableEq L](b:(N:ℕ)→Fin N→L)(ρ:L→ℝ)
    (H:∀l,Tendsto (fun N:ℕ↦(blockSize (b N) l:ℝ)/N) atTop (𝓝 (ρ l)))
    {lam:ℝ}(Lam:0≤lam){k:ℕ}(K:0<k):
    Tendsto (fun N↦generalPhysical b k N lam) atTop (𝓝 ((-lam/(16*π^2))^k*graphLimit k ρ)):=by
  have A:= (graph_poly_limit (fun N l↦blockSize (b N) l) ρ H K).const_mul ((-lam/(16*π^2))^k)
  apply A.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N N0
  unfold generalPhysical
  rw [general_color (by omega:0<2*k),pow_mul,scale_square Lam N0]
  have E:(∑p:Pairing (2*k),(graphPoly (blockSize (b N)) p:ℂ))=
      ((∑p:Pairing (2*k),(graphPoly (blockSize (b N)) p:ℝ)):ℂ):=by push_cast;rfl
  rw [E,←Complex.ofReal_pow]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.re_sum,Complex.natCast_re]
  let C:ℝ:=-lam/(16*π^2)
  let S:ℝ:=∑p:Pairing (2*k),(graphPoly (blockSize (b N)) p:ℝ)
  rw [show -lam/(16*π^2*N)=C/(N:ℝ) by unfold C;ring]
  change C^k*(S/(N:ℝ)^(k+1))=(C/(N:ℝ))^k*S/N
  rw [div_pow C (N:ℝ) k,pow_succ (N:ℝ) k]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ac_rfl
#print axioms graph_poly_limit
#print axioms actual_physical_planar
end AdS5CFT4.Localization.SurfacePairing
