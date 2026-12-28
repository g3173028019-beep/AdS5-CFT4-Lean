import AdS5CFT4.Protected.UnequalOrbitalSpinMeasure
import Mathlib.Tactic
noncomputable section
namespace AdS5CFT4.Protected.UnequalCollinear
open Finset
def Z(d e:ℝ)(l:ℕ):ℝ:=∑k∈range (l+1),u d e l k
def S1(d e:ℝ)(l:ℕ):ℝ:=∑k∈range (l+1),(k:ℝ)*u d e l k
def S2(d e:ℝ)(l:ℕ):ℝ:=∑k∈range (l+1),(k:ℝ)^2*u d e l k
def tot(d e:ℝ)(l:ℕ):ℝ:=2*l+d+e-2
def suc(e:ℝ)(l:ℕ):ℝ:=l+e-1
def A(e:ℝ)(l:ℕ):ℝ:=l*suc e l
def mean(d e:ℝ)(l:ℕ):ℝ:=S1 d e l/Z d e l
def var(d e:ℝ)(l:ℕ):ℝ:=S2 d e l/Z d e l-mean d e l^2
lemma zpos{d e:ℝ}(hd:0<d)(he:0<e)(l:ℕ):0<Z d e l:=by
 unfold Z;exact sum_pos' (fun k _=>(upos hd he l k).le) ⟨0,mem_range.mpr (by omega),upos hd he l 0⟩
lemma shift_diff{d e:ℝ}(hd:0<d)(he:0<e)(l:ℕ)(g:ℕ→ℝ):
 (∑k∈range (l+1),(g k*L d k-g (k+1)*R e l k)*u d e l k)=0:=by
 calc
  _ = (∑k∈range (l+1),g k*(L d k*u d e l k))-(∑k∈range (l+1),g (k+1)*(R e l k*u d e l k)) := by
    rw [←sum_sub_distrib];apply sum_congr rfl;intro k _;ring
  _ = 0 := sub_eq_zero.mpr (measured_shift hd he l g)
theorem moment1{d e:ℝ}(hd:0<d)(he:0<e)(l:ℕ):tot d e l*S1 d e l=A e l*Z d e l:=by
 have W:=shift_diff hd he l (fun _=>1)
 simp only [one_mul] at W
 have K(k:ℕ):(L d k-R e l k)*u d e l k=tot d e l*((k:ℝ)*u d e l k)-A e l*u d e l k:=by unfold L R tot A suc;ring
 simp_rw [K,sum_sub_distrib,←mul_sum] at W
 exact sub_eq_zero.mp W
theorem moment2{d e:ℝ}(hd:0<d)(he:0<e)(l:ℕ):(tot d e l-1)*S2 d e l=(A e l+d-1)*S1 d e l:=by
 have W:=shift_diff hd he l (fun k=>(k:ℝ)-1)
 have E(k:ℕ):((k+1:ℕ):ℝ)-1=k:=by push_cast;ring
 simp only [E] at W
 have K(k:ℕ):(((k:ℝ)-1)*L d k-(k:ℝ)*R e l k)*u d e l k=(tot d e l-1)*((k:ℝ)^2*u d e l k)-(A e l+d-1)*((k:ℝ)*u d e l k):=by unfold L R tot A suc;ring
 simp_rw [K,sum_sub_distrib,←mul_sum] at W
 exact sub_eq_zero.mp W
theorem mean_exact{d e:ℝ}(hd:1<d)(he:1<e)(l:ℕ):mean d e l=A e l/tot d e l:=by
 have P:0<tot d e l:=by unfold tot;linarith [Nat.cast_nonneg (α:=ℝ) l]
 unfold mean;apply (div_eq_div_iff (zpos (by linarith) (by linarith) l).ne' P.ne').2
 linarith only [moment1 (show 0<d by linarith) (show 0<e by linarith) l]
theorem variance_exact{d e:ℝ}(hd:1<d)(he:1<e){l:ℕ}(hl:0<l):var d e l=
 (l:ℝ)*suc e l*(tot d e l-suc e l)*(tot d e l-l)/((tot d e l)^2*(tot d e l-1)):=by
 have P:0<tot d e l-1:=by unfold tot;linarith [show (1:ℝ)≤l by exact_mod_cast hl]
 have Q:0<tot d e l:=by linarith
 have H:S2 d e l=(A e l+d-1)*S1 d e l/(tot d e l-1):=(eq_div_iff P.ne').2 (by linarith only [moment2 (show 0<d by linarith) (show 0<e by linarith) l])
 have K:S2 d e l/Z d e l=(A e l+d-1)/(tot d e l-1)*mean d e l:=by rw [H,mean];ring
 rw [var,K,mean_exact hd he]
 field_simp [Q.ne',P.ne'];unfold tot A suc;ring
theorem exact_com_sharing{d e:ℝ}(hd:1<d)(he:1<e)(l:ℕ):mean d e l=(l:ℝ)*(l+(e-1))/(2*l+(d-1)+(e-1)):=by
 rw [mean_exact hd he];unfold A tot suc;congr 1 <;>ring
#print axioms moment1
#print axioms moment2
#print axioms mean_exact
#print axioms variance_exact
#print axioms exact_com_sharing
end AdS5CFT4.Protected.UnequalCollinear
