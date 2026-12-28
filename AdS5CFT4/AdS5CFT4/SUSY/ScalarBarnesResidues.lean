import AdS5CFT4.SUSY.MixedDigammaPoles
import AdS5CFT4.SUSY.ScalarMellinCasimirBasis
import Mathlib.Algebra.Group.ForwardDiff

/-! # Signed residues of the original scalar Mellin-to-spectrum projector
Set s=4+2x in Γ(s/2+n+4)Γ(s/2−n−2)/Γ(s/2−1)², the source
inversion kernel before its twist-dependent external normalization. The
physical contour surrounds precisely x=0,...,n. We compute its finite
residues, not a divergent vertical integral of its polynomial part. -/
open Real Filter Finset
open scoped Topology
noncomputable section
namespace AdS5CFT4.SUSY.StringTowers
open OneLoopLC TwistFour Hahn

def kernelGamma (n:ℕ)(x:ℂ):=Complex.Gamma (x-n)*Complex.Gamma (x+n+6)/Complex.Gamma (x+1)^2
def res (n j:ℕ):ℝ:=(-1:ℝ)^(n-j)*fac (n+5+j)/(fac (n-j)*fac j^2)
def signedBin (n j:ℕ):ℝ:=(-1:ℝ)^(n-j)*n.choose j

theorem signed_gamma (n:ℕ):Tendsto (fun h:ℂ↦h*Complex.Gamma (h-n)) hole (𝓝 ((-1:ℂ)^n/(n.factorial:ℂ))):=by
  have I:Tendsto (fun h:ℂ↦h) hole (𝓝 0):=nhdsWithin_le_nhds
  induction n with
  | zero=>simpa using Complex.tendsto_self_mul_Gamma_nhds_zero
  | succ n ih=>
    let d:=fun h:ℂ↦h-((n+1:ℕ):ℂ)
    have D:Tendsto d hole (𝓝 (-((n+1:ℕ):ℂ))):=by simpa [d] using I.sub_const ((n+1:ℕ):ℂ)
    have N:-((n+1:ℕ):ℂ)≠0:=neg_ne_zero.mpr (by exact_mod_cast Nat.succ_ne_zero n)
    have T:=ih.div D N
    have eq:((-1:ℂ)^n/(n.factorial:ℂ))/(-((n+1:ℕ):ℂ))=(-1:ℂ)^(n+1)/((n+1).factorial:ℂ):=by
      rw [Nat.factorial_succ,pow_succ];push_cast;field_simp [(by exact_mod_cast n.factorial_ne_zero:(n.factorial:ℂ)≠0),(by exact_mod_cast n.succ_ne_zero:(n:ℂ)+1≠0)] <;>ring
    rw [eq] at T;apply T.congr'
    filter_upwards [D.eventually_ne N] with h H
    have G:=Complex.Gamma_add_one (d h) H;rw [show d h+1=h-n by unfold d;push_cast;ring] at G
    change h*Complex.Gamma (h-n)/d h=h*Complex.Gamma (d h)
    rw [G];field_simp [H]

theorem actual_residue {n j:ℕ}(J:j≤n):
    Tendsto (fun h:ℂ↦h*kernelGamma n (j+h)) hole (𝓝 ((res n j:ℝ):ℂ)):=by
  have I:Tendsto (fun h:ℂ↦h) hole (𝓝 0):=nhdsWithin_le_nhds
  have U:Tendsto (fun h:ℂ↦(j:ℂ)+h+n+6) hole (𝓝 (((n+5+j:ℕ):ℂ)+1)):=by
    convert ((I.const_add (j:ℂ)).add_const (n:ℂ)).add_const 6 using 1;push_cast;congr 1;ring
  have L:Tendsto (fun h:ℂ↦(j:ℂ)+h+1) hole (𝓝 ((j:ℂ)+1)):=by simpa using (I.const_add (j:ℂ)).add_const 1
  have E:∀k:ℕ,0<((k:ℂ)+1).re:=by intro k;simp;positivity
  have H:=((signed_gamma (n-j)).mul ((gamma_diff (E _)).continuousAt.tendsto.comp U)).div
    (((gamma_diff (E _)).continuousAt.tendsto.comp L).pow 2) (by rw [Complex.Gamma_nat_eq_factorial];positivity)
  simp only [Complex.Gamma_nat_eq_factorial] at H
  have W:(-1:ℂ)^(n-j)/((n-j).factorial:ℂ)*((n+5+j).factorial:ℂ)/(j.factorial:ℂ)^2=((res n j:ℝ):ℂ):=by unfold res fac;push_cast;ring
  rw [←W];apply H.congr'
  filter_upwards with h
  change h*Complex.Gamma (h-((n-j:ℕ):ℂ))*Complex.Gamma ((j:ℂ)+h+n+6)/Complex.Gamma (j+h+1)^2=_
  rw [show h-((n-j:ℕ):ℂ)=j+h-n by rw [Nat.cast_sub J];ring];unfold kernelGamma;ring

/-- Unit forward difference of a binomial extracts one lower binomial;
the signed weights are exactly all enclosed residues, not a positive fit. -/
theorem newton (n k A:ℕ):
    ∑j∈range (n+1),signedBin n j*((A+j).choose (n+k):ℝ)=(A.choose k:ℝ):=by
  have H:=congrFun (fwdDiff_iter_choose (R:=ℝ) k n) A
  rw [fwdDiff_iter_eq_sum_shift] at H;simpa [signedBin,zsmul_eq_mul] using H

#print axioms actual_residue
#print axioms newton
end AdS5CFT4.SUSY.StringTowers
