import AdS5CFT4.Protected.BulkBubbleAdS5Spectrum
import AdS5CFT4.Protected.S5HeatTraceSpectrum
import Mathlib.Topology.Algebra.InfiniteSum.Real

noncomputable section
namespace AdS5CFT4.Protected.KKScalarBubble
open Real Filter Finset
open AdS5CFT4.Protected.BulkBubbleAdS5
open AdS5CFT4.Protected.S5Heat

def cum(h:ℕ):ℝ:=((h:ℝ)+1)*(h+2)*(h+3)*(h+4)*(2*h+5)/120
def moment(h:ℕ):ℝ:=∑ k∈range (h+1),S5Heat.multiplicity k*(((h:ℝ)+3)^2-((k:ℝ)+2)^2)
def momClosed(h:ℕ):ℝ:=((h:ℝ)+1)*(h+2)*(h+3)*(h+4)*(h+5)*(2*h+5)*(2*h+7)/840
def B(h:ℕ):ℝ:=((h:ℝ)+1)*(h+2)*(h+3)^3*(h+4)*(h+5)/(1680*π^2)

theorem actual_cum(h:ℕ):(∑ k∈range (h+1),S5Heat.multiplicity k)=cum h:=by
 induction h with
 | zero=>norm_num [cum,S5Heat.multiplicity]
 | succ h ih=>rw [sum_range_succ,ih];unfold cum S5Heat.multiplicity;push_cast;ring
lemma moment_succ(h:ℕ):moment (h+1)=moment h+(2*(h:ℝ)+7)*cum (h+1):=by
 have E:(∑ k∈range (h+1),S5Heat.multiplicity k*((((h+1:ℕ):ℝ)+3)^2-((k:ℝ)+2)^2))=moment h+(2*(h:ℝ)+7)*(∑ k∈range (h+1),S5Heat.multiplicity k):=by
  unfold moment;rw [mul_sum,←sum_add_distrib]
  apply sum_congr rfl;intro k _;push_cast;ring
 have J : moment (h+1)=(∑ k∈range (h+1),S5Heat.multiplicity k*((((h+1:ℕ):ℝ)+3)^2-((k:ℝ)+2)^2))+S5Heat.multiplicity (h+1)*((((h+1:ℕ):ℝ)+3)^2-(((h+1:ℕ):ℝ)+2)^2) := by
  unfold moment
  rw [sum_range_succ]
 rw [J,E,show cum (h+1)=(∑ k∈range (h+1),S5Heat.multiplicity k)+S5Heat.multiplicity (h+1) by rw [←actual_cum,sum_range_succ]]
 push_cast
 ring

theorem actual_moment(h:ℕ):moment h=momClosed h:=by
 induction h with
 | zero=>norm_num [moment,momClosed,S5Heat.multiplicity]
 | succ h ih=>rw [moment_succ,ih];unfold momClosed cum;push_cast;ring

theorem actual_one_weight(h k:ℕ)(K:k≤h):
 weight ((k:ℝ)+4) ((k:ℝ)+4) (h-k)=((h:ℝ)+3)^2*(((h:ℝ)+3)^2-((k:ℝ)+2)^2)/(2*π^2*(2*(h:ℝ)+7)*(2*(h:ℝ)+5)):=by
 have H:0≤(h:ℝ):=Nat.cast_nonneg h
 unfold weight packet
 rw [Nat.cast_sub K]
 field_simp [show 2*(h:ℝ)+7≠0 by linarith,show 2*(h:ℝ)+5≠0 by linarith,Real.pi_ne_zero] <;>ring_nf
 have HZ:35+(h:ℝ)*24+(h:ℝ)^2*4≠0:=by positivity
 field_simp [HZ] <;>ring

theorem actual_all_weight(h:ℕ):
 (∑ k∈range (h+1),S5Heat.multiplicity k*weight ((k:ℝ)+4) ((k:ℝ)+4) (h-k))=B h:=by
 calc
  _=((h:ℝ)+3)^2/(2*π^2*(2*(h:ℝ)+7)*(2*(h:ℝ)+5))*moment h:=by
    unfold moment;rw [mul_sum];apply sum_congr rfl;intro k K
    rw [actual_one_weight h k (by have:=mem_range.mp K;omega)];ring
  _=_:=by
    rw [actual_moment];unfold momClosed B
    have H:0≤(h:ℝ):=Nat.cast_nonneg h
    field_simp [show 2*(h:ℝ)+7≠0 by linarith,show 2*(h:ℝ)+5≠0 by linarith,Real.pi_ne_zero] <;>ring


#print axioms actual_cum
#print axioms actual_moment
#print axioms actual_all_weight
end AdS5CFT4.Protected.KKScalarBubble
