import AdS5CFT4.Perturbative.CorrelatorNullPrefactor

/-! Five-point one-loop insertion and the dependence of the box integral on external normalization. See arXiv:1108.3557v3. -/
noncomputable section
namespace AdS5CFT4.Perturbative.CorrelatorNull
open FourMass Finset

def external(x:X):ℂ:=adj x*sInv x*tInv x
def spokes(x:X)(y:V ℂ):ℂ:=
    FourMass.dist (x 0) y*FourMass.dist (x 1) y*FourMass.dist (x 2) y*FourMass.dist (x 3) y

/-- All ten pair distances in the original complete five-vertex graph. -/
def fgraph1(x:X)(y:V ℂ):ℂ:=
    1/(FourMass.dist (x 0) (x 1)*FourMass.dist (x 0) (x 2)*FourMass.dist (x 0) (x 3)*FourMass.dist (x 0) y*
      FourMass.dist (x 1) (x 2)*FourMass.dist (x 1) (x 3)*FourMass.dist (x 1) y*
      FourMass.dist (x 2) (x 3)*FourMass.dist (x 2) y*FourMass.dist (x 3) y)

private theorem regroup (a b c d s t u v w z:ℂ):
    a*s*d*u*b*t*v*c*w*z=(a*b*c*d*s*t)*(u*v*w*z):=by ring

theorem complete_graph_den(x:X)(y:V ℂ):
    fgraph1 x y=1/(external x*spokes x y):=by
  unfold fgraph1 external adj a b c d sInv tInv spokes
  rw [FourMass.dist_symm (x 0) (x 3)]
  rw [regroup]

def insert1(x:X)(y:V ℂ)(κ:ℂ):ℂ:=κ*external x*fgraph1 x y
def loopBox(x:X)(y:V ℂ)(κ:ℂ):ℂ:=κ/spokes x y

theorem insertion_box(x:X)(y:V ℂ)(κ:ℂ)(E:external x≠0):
    insert1 x y κ=loopBox x y κ:=by
  rw [insert1,complete_graph_den,loopBox]
  simp [div_eq_mul_inv,mul_inv_rev,mul_comm,mul_left_comm,mul_assoc,E]

 
def corr1(h:Harm)(x:X)(y:V ℂ)(κ₀ κ₁:ℂ)(dA:ℕ):ℂ:=
    2*((dA:ℂ)*κ₀^4)*(Rpoly h x/adj x)*insert1 x y κ₁

def canceledRatio(h:Harm)(x:X)(y:V ℂ)(κ₁:ℂ):ℂ:=
    2*(Rpoly h x/HP h)*loopBox x y κ₁

theorem physical_offshell_ratio(h:Harm)(x:X)(y:V ℂ)(κ₀ κ₁:ℂ)(dA:ℕ)
    (C:(dA:ℂ)≠0)(K:κ₀≠0)(H:HP h≠0)(E:external x≠0):
    corr1 h x y κ₀ κ₁ dA/born (edgeCov h x κ₀) dA=canceledRatio h x y κ₁:=by
  have D:adj x≠0:=fun Z=>E (by simp [external,Z])
  rw [corr1,insertion_box x y κ₁ E,born_physical,canceledRatio]
  field_simp [C,K,H,D]

theorem null_inserted_ratio(h:Harm)(x:X)(y:V ℂ)(κ₁:ℂ)
    (N:nullEdge x)(H:HP h≠0):
    canceledRatio h x y κ₁=2*(sInv x*tInv x)*loopBox x y κ₁:=by
  rw [canceledRatio,null_prefactor h x N H]

/- Related conventions in arXiv:1007.3246v3. -/
def alternateRatio(h:Harm)(x:X)(g:ℂ):ℂ:=2*(Rpoly h x/HP h)*(sInv x*tInv x)*g

theorem alternate_null(h:Harm)(x:X)(g:ℂ)(N:nullEdge x)(H:HP h≠0):
    alternateRatio h x g=2*(sInv x*tInv x)^2*g:=by
  rw [alternateRatio,null_prefactor h x N H]
  ring

theorem normalization_difference(h:Harm)(x:X)(y:V ℂ)(κ₁:ℂ)
    (N:nullEdge x)(H:HP h≠0)(S:sInv x*tInv x≠0)(U:sInv x*tInv x≠1)
    (B:loopBox x y κ₁≠0):
    alternateRatio h x (loopBox x y κ₁)≠canceledRatio h x y κ₁:=by
  rw [alternate_null h x _ N H,null_inserted_ratio h x y κ₁ N H]
  intro Z
  have E:(2*(sInv x*tInv x)*loopBox x y κ₁)*(sInv x*tInv x-1)=0:=by
    linear_combination Z
  exact U (sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_left (mul_ne_zero
    (mul_ne_zero (by norm_num) S) B)))

#print axioms insertion_box
#print axioms physical_offshell_ratio
#print axioms normalization_difference
end AdS5CFT4.Perturbative.CorrelatorNull
