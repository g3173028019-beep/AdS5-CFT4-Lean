import AdS5CFT4.Localization.ReplicaHyperbolicFrame
import AdS5CFT4.Localization.ReplicaBlackHole
/-! # Full Euclidean Ricci tensor of the replica background
The noncommuting H³ frame changes S³ curvature +2δ to −2δ. This is a
direct contraction of the actual hyperspace connection and its derivatives,
not a sign replacement in the round-sphere Hawking–Page theorem. -/
open Real Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.ReplicaEinstein
open AdS5CFT4.Moduli.Black AdS5CFT4.Moduli.Black.Ix AdS5CFT4.Moduli.Global
open ReplicaHyperbolicFrame ReplicaBlackHole
def tr (f : ℝ→ℝ) (u : ℝ) (a : Ix) := sum5 (fun k ↦Gamma f u k k a)
def ric (f : ℝ→ℝ) (u : ℝ) (a b : Ix) :=
  deriv (fun s ↦Gamma f s r b a) u - (if b=r then deriv (fun s ↦tr f s a) u else 0) +
  sum5 (fun k ↦sum5 (fun l ↦Gamma f u k k l*Gamma f u l b a-Gamma f u k b l*Gamma f u l k a-
    br l k b*Gamma f u k l a))
private theorem de_rad {f d : ℝ→ℝ} {u dd : ℝ} (h : 0<u) (hp : 0<f u)
    (hf : ∀z>0,HasDerivAt f (d z) z) (hd : HasDerivAt d dd u) (a b : Ix) :
    deriv (fun s ↦Gamma f s r b a) u = if a=b then rPiece u (f u) (d u) dd a else 0 := by
  by_cases E : a=b
  · subst b;rw [if_pos rfl,←d_radial_piece h hp hf hd a]
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [eventually_gt_nhds h,(hf u h).continuousAt (Ioi_mem_nhds hp)] with s hs pos
    rw [symbols hs (hf s hs) pos,euclidean_symbols hs (hf s hs) pos];simp [sym,ang,angular]
  · rw [if_neg E]
    have H : (fun s ↦Gamma f s r b a) =ᶠ[𝓝 u] (fun _ ↦ (0:ℝ)) := by
      filter_upwards [eventually_gt_nhds h,(hf u h).continuousAt (Ioi_mem_nhds hp)] with s hs pos
      rw [symbols hs (hf s hs) pos]
      cases a <;>cases b <;>simp_all [sym,staticSym,ang,angular,eq_comm]
    rw [H.deriv_eq];simp
private theorem tr_form {f : ℝ→ℝ} {u d : ℝ} (h : 0<u) (hp : 0<f u) (hf : HasDerivAt f d u) (a : Ix) :
    tr f u a=(if a=r then 3/u else if a=x 0 then -2 else 0) := by
  unfold tr
  simp only [symbols h hf hp]
  rcases a with (_|_|i) <;>try fin_cases i
  all_goals norm_num [sum5,Fin.sum_univ_three,sym,staticSym,ang,angular,A,AdS4CFT3.OneLoop.Frame.eps] <;> ring
private theorem de_tr {f d : ℝ→ℝ} {u : ℝ} (h : 0<u) (hp : 0<f u) (hf : ∀z>0,HasDerivAt f (d z) z) (a : Ix) :
    deriv (fun s ↦tr f s a) u=if a=r then -3/u^2 else 0 := by
  have E : (fun s ↦tr f s a) =ᶠ[𝓝 u] (fun s ↦if a=r then 3/s else if a=x 0 then -2 else 0) := by
    filter_upwards [eventually_gt_nhds h,(hf u h).continuousAt (Ioi_mem_nhds hp)] with s hs pos
    exact tr_form hs pos (hf s hs) a
  rw [E.deriv_eq]
  split_ifs <;>simp_all

set_option maxHeartbeats 950000 in
theorem einstein {m u : ℝ} (u0 : 0<u) (hp : 0<f m u) (a b : Ix) :
    ric (f m) u a b=(-4)*ReplicaHyperbolicFrame.metric (f m) u a b := by
  rw [ric,de_rad u0 hp (fun _ h ↦f_der h m) (fd_der u0 m),de_tr u0 hp (fun _ h ↦f_der h m)]
  simp only [symbols u0 (f_der u0 m) hp]
  rcases a with (_|_|i) <;>rcases b with (_|_|j) <;>try fin_cases i <;>try fin_cases j
  all_goals norm_num [rPiece,sum5,Fin.sum_univ_three,sym,staticSym,ang,br,angular,A,C,
    AdS4CFT3.OneLoop.Frame.eps,eDiag,ReplicaHyperbolicFrame.metric]
  all_goals field_simp [hp.ne',u0.ne'] <;> try simp only [f,fd,fdd] <;>field_simp [u0.ne'] <;>ring <;>simp [eq_comm]
  all_goals split_ifs at * <;> simp_all
#print axioms einstein
end AdS5CFT4.Localization.ReplicaEinstein




