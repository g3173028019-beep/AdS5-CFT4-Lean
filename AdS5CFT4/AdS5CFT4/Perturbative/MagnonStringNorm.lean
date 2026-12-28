import AdS5CFT4.Perturbative.MagnonStringRadius
import AdS5CFT4.Perturbative.MagnonStringCharges
import AdS5CFT4.Perturbative.MagnonBoundNorm
/-! # Geometric relative norm of the finite-g ordered-string candidate.
The asymptotic ordered coordinate wave uses the actual constituent
momentum-marker products over each suffix. After fixing the overall
Bloch coordinate (not square-summable), every vacancy weight strictly
decays at finite g in the right exterior domain. The exact measured
relative norm follows from the reused geometric product theorem.
This is the asymptotic candidate norm, not a derivation of a complete
all-loop spin-chain wavefunction or finite-volume Hilbert space. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MagnonString
open Complex Finset
set_option backward.isDefEq.respectTransparency false
theorem suffix_marker(g v:ℝ)(Q j k:ℕ)(G:0<g)(V:2*g<v):
    (∏ a∈range k,marker g v Q (j+a))=xLink g v Q j/xLink g v Q (j+k):=by
  induction k with
  | zero=>simp [link_ne g v Q j G V]
  | succ k ih=>
    rw [prod_range_succ,ih,marker]
    have E:j+(k+1)=j+k+1:=by omega
    rw [E]
    field_simp [link_ne g v Q (j+k) G V,link_ne g v Q (j+k+1) G V]
def vacancyWeight(g v:ℝ)(n:ℕ)(i:Fin n):ℂ:=xLink g v (n+1) (i.val+1)/xLink g v (n+1) (n+1)
def relativeWave(g v:ℝ)(n:ℕ)(r:Fin n→ℕ):ℂ:=∏ i,vacancyWeight g v n i^(r i)
theorem actual_vacancy_suffix(g v:ℝ)(n:ℕ)(i:Fin n)(G:0<g)(V:2*g<v):
    (∏ a∈range (n-i.val),marker g v (n+1) (i.val+1+a))=vacancyWeight g v n i:=by
  rw [suffix_marker g v (n+1) (i.val+1) (n-i.val) G V]
  unfold vacancyWeight
  have E:i.val+1+(n-i.val)=n+1:=by omega
  rw [E]
theorem actual_weight_decay(g v:ℝ)(n:ℕ)(i:Fin n)(G:0<g)(V:2*g<v):
    normSq (vacancyWeight g v n i)<1:=by
  have P:=interior_link_smaller g v (n+1) (i.val+1) G V (by omega) (by omega)
  have Q:0<‖xLink g v (n+1) (n+1)‖:=lt_trans zero_lt_one (link_spec g v (n+1) (n+1) G V).1
  have S:‖vacancyWeight g v n i‖<1:=by unfold vacancyWeight;rw [norm_div];exact (div_lt_one Q).2 P
  rw [normSq_eq_norm_sq]
  nlinarith [norm_nonneg (vacancyWeight g v n i)]
theorem measured_norm(g v:ℝ)(n:ℕ)(G:0<g)(V:2*g<v):
    HasSum (fun r:Fin n→ℕ=>normSq (relativeWave g v n r))
      (∏ i:Fin n,(1-normSq (vacancyWeight g v n i))⁻¹):=by
  have H:=MagnonRep.Cluster.relative_geometric (fun i:Fin n=>normSq (vacancyWeight g v n i))
    (fun _=>normSq_nonneg _) (fun i=>actual_weight_decay g v n i G V)
  simpa only [relativeWave,map_prod,map_pow] using H
end AdS5CFT4.Perturbative.MagnonString
#print axioms AdS5CFT4.Perturbative.MagnonString.measured_norm
