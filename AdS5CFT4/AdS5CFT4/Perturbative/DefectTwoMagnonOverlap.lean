import AdS5CFT4.Perturbative.DefectTwoMagnonTrace

/-! Literal two-impurity MPS overlap with the independently measured
periodic coordinate wave. The earlier ordered site/gap equivalence and
the true color trace combine to count all sites and the cyclic seam. -/
noncomputable section
namespace AdS5CFT4.Perturbative.DefectTwoMagnon
open Matrix Finset
open AdS5CFT4.Localization.RankJumpNahm (X Z)
open AdS5CFT4.Perturbative.BetheTwo (Sites GapPositions siteWave siteNorm gapPositions true_periodic_norm)
open AdS5CFT4.Perturbative.BMN.TwoLoop (modeF reflected phase_pow)
set_option backward.isDefEq.respectTransparency false

def twoSiteTrace(k J:ℕ)(p:Sites (J+2)):ℂ:=
  (Z k^(p.val.1:ℕ)*X k*Z k^((p.val.2:ℕ)-(p.val.1:ℕ)-1)*X k*
    Z k^(J+2-(p.val.2:ℕ)-1)).trace

theorem literal_site_gap(k J:ℕ)(p:Sites (J+2)):
    twoSiteTrace k J p=gapTrace k ((p.val.2:ℕ)-(p.val.1:ℕ)-1)
      (J-((p.val.2:ℕ)-(p.val.1:ℕ)-1)):=by
  let a:ℕ:=p.val.1
  let b:ℕ:=J+2-(p.val.2:ℕ)-1
  let r:ℕ:=(p.val.2:ℕ)-(p.val.1:ℕ)-1
  have E:b+a=J-r:=by
    unfold a b r
    have P:=p.property
    have Q:=p.val.2.isLt
    omega
  unfold twoSiteTrace gapTrace
  change (Z k^a*X k*Z k^r*X k*Z k^b).trace=((X k*Z k^r)*(X k*Z k^(J-r))).trace
  rw [show Z k^a*X k*Z k^r*X k*Z k^b=Z k^a*((X k*Z k^r)*X k*Z k^b) by noncomm_ring,
    Matrix.trace_mul_comm,show (X k*Z k^r*X k*Z k^b)*Z k^a=(X k*Z k^r)*(X k*(Z k^b*Z k^a)) by noncomm_ring,
    ←pow_add,E]

def overlap(k J:ℕ)(z:ℂ):ℂ:=∑p:Sites (J+2),siteWave J z p*twoSiteTrace k J p

def gapRead(k J:ℕ)(z:ℂ)(r:ℕ):ℂ:=modeF z r*gapTrace k r (J-r)

theorem weighted(k J:ℕ)(z:ℂ):
    overlap k J z=∑r:Fin (J+1),((J+1-(r:ℕ):ℕ):ℂ)*gapRead k J z r:=by
  unfold overlap
  rw [Fintype.sum_equiv (gapPositions J) _ (fun q:GapPositions J=>gapRead k J z q.1)]
  · rw [Fintype.sum_sigma]
    simp
  · intro p
    rw [literal_site_gap]
    rfl

theorem reflected_gap(k J:ℕ)(z:ℂ)(Z0:z≠0)(per:z^(J+1)=1)(r:ℕ)(R:r≤J):
    gapRead k J z (J-r)=gapRead k J z r:=by
  unfold gapRead
  rw [reflected Z0 per R,show J-(J-r)=r by omega,gap_reflect]

theorem weighted_reflect(k J:ℕ)(z:ℂ)(Z0:z≠0)(per:z^(J+1)=1):
    overlap k J z=∑r:Fin (J+1),((r:ℂ)+1)*gapRead k J z r:=by
  rw [weighted]
  calc
    _=∑r:Fin (J+1),((J+1-((Fin.revPerm r:Fin (J+1)):ℕ):ℕ):ℂ)*
      gapRead k J z (Fin.revPerm r):=
      (Equiv.sum_comp (Fin.revPerm:Equiv.Perm (Fin (J+1))) _).symm
    _=_:=by
      apply sum_congr rfl
      intro r _
      have E:((Fin.revPerm r:Fin (J+1)):ℕ)=J-(r:ℕ):=by simp [Fin.revPerm,Fin.rev]
      rw [E,reflected_gap k J z Z0 per _ (by have:=r.isLt;omega),
        show J+1-(J-(r:ℕ))=(r:ℕ)+1 by have:=r.isLt;omega]
      push_cast
      rfl

theorem actual_cyclic_overlap(k J:ℕ)(z:ℂ)(Z0:z≠0)(per:z^(J+1)=1):
    overlap k J z=((J:ℂ)+2)/2*∑r:Fin (J+1),gapRead k J z r:=by
  have E:2*overlap k J z=((J:ℂ)+2)*∑r:Fin (J+1),gapRead k J z r:=by
    rw [weighted,two_mul]
    have P:=weighted_reflect k J z Z0 per
    rw [weighted] at P
    nth_rw 2 [P]
    rw [←sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro r _
    push_cast [Nat.cast_sub (show (r:ℕ)≤J+1 from r.isLt.le)]
    ring
  linear_combination (1/2:ℂ)*E

theorem finite_color_readout(k J:ℕ)(z:ℂ)(Z0:z≠0)(per:z^(J+1)=1):
    overlap k J z=((J:ℂ)+2)/2*∑r:Fin (J+1),modeF z r*
      (∑i:Fin k,∑j:Fin k,(edgeWeight k i j:ℂ)*(AdS5CFT4.Localization.RankJumpNahm.t k j:ℂ)^(r:ℕ)*
        (AdS5CFT4.Localization.RankJumpNahm.t k i:ℂ)^(J-(r:ℕ))) :=by
  rw [actual_cyclic_overlap k J z Z0 per]
  simp only [gapRead,actual_color_gap]

#print axioms actual_cyclic_overlap
#print axioms finite_color_readout
end AdS5CFT4.Perturbative.DefectTwoMagnon
