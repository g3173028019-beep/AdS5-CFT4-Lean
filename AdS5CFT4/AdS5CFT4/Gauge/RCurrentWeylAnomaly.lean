import AdS5CFT4.Gauge.RCurrentSourcePair
/-! # Local parity-even Weyl anomaly from the actual regulated current correlator
The generating functional is the bilocal two-current term paired with
real compact sources, with its symmetry factor 1/2. Two derivatives of
the true correlation and one integration by parts yield the complete
gauge-invariant F² form, including cross-polarizations. -/
noncomputable section
namespace AdS5CFT4.Gauge.RDistribution
open AdS5CFT4.Protected.Witten AdS5CFT4.Protected.Witten.MaxwellSource Real MeasureTheory
def W2 (C a:ℝ) (A:Idx→Test):ℝ:=(1/2:ℝ)*∑i:Idx,∑j:Idx,JJ C a i j (corr (A i) (A j))
def fStrength (A:Idx→Test) (i j:Idx):Test:=((A j).dp i).sub ((A i).dp j)
def squareF (A:Idx→Test):ℝ:=∑i:Idx,∑j:Idx,pair (fStrength A i j) (fStrength A i j)

private lemma dirpair (f g:Test) (i j:Idx):D j (D i (corr f g).val) 0= -pair (f.dp j) (g.dp i):=by
  rw [corrD,corrD,corr_zero,parts]
private lemma pair_comm (f g:Test):pair f g=pair g f:=by unfold pair;simp_rw [mul_comm]
private lemma pair_diff (f g:Test):pair (f.sub g) (f.sub g)=pair f f+pair g g-2*pair g f:=by
  have e(x:E4):(f.val x-g.val x)*(f.val x-g.val x)=f.val x*f.val x+g.val x*g.val x-2*(g.val x*f.val x):=by ring
  change (∫x:E4,(f.val x-g.val x)*(f.val x-g.val x))=_
  simp_rw [e]
  have A:Integrable (fun x=>f.val x*f.val x+g.val x*g.val x):=(pair_L1 f f).add (pair_L1 g g)
  have B:Integrable (fun x=>2*(g.val x*f.val x)):=(pair_L1 g f).const_mul 2
  rw [integral_sub A B,integral_add (pair_L1 f f) (pair_L1 g g),integral_const_mul];rfl

private def kin (A:Idx→Test) (i j:Idx):=pair ((A i).dp j) ((A i).dp j)
private def cross (A:Idx→Test) (i j:Idx):=pair ((A i).dp j) ((A j).dp i)
theorem physical_contact (A:Idx→Test):
    (∑i:Idx,∑j:Idx,transverse i j (corr (A i) (A j)).val 0)= -(squareF A)/2:=by
  have each (i j:Idx):transverse i j (corr (A i) (A j)).val 0=
      (if i=j then -(∑k:Idx,kin A i k) else 0)+cross A i j:=by
    unfold transverse;simp_rw [dirpair]
    by_cases e:i=j
    · subst j;simp [eta,kin,cross,Finset.sum_neg_distrib]
    · simp [eta,e,cross]
  have crossval (i j:Idx):pair (fStrength A i j) (fStrength A i j)=kin A j i+kin A i j-2*cross A i j:=
    pair_diff _ _
  simp_rw [each]
  unfold squareF;simp_rw [crossval]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]
  have swap:(∑i:Idx,∑j:Idx,kin A j i)=(∑i:Idx,∑j:Idx,kin A i j):=Finset.sum_comm
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.sum_neg_distrib,swap]
  ring

theorem generating_shift (C:ℝ) {a b:ℝ} (ha:0<a) (h:a≤b) (A:Idx→Test):
    W2 C a A-W2 C b A= -(π^2*C/24)*log (b/a)*squareF A:=by
  unfold W2;rw [←mul_sub,←Finset.sum_sub_distrib];simp_rw [←Finset.sum_sub_distrib,JJ_shift C ha h]
  simp_rw [←Finset.mul_sum];rw [physical_contact];ring
#print axioms physical_contact
#print axioms generating_shift
end AdS5CFT4.Gauge.RDistribution
