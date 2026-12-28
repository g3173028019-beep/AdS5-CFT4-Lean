import AdS5CFT4.SUSY.GaugeScalarMixedJetP
import AdS5CFT4.SUSY.FullMixedTaggedTrace
import AdS5CFT4.SUSY.SingletonBargmannGram
/-! Actual finite-color length-two selected mixed F⁺Z and
gaugino one-derivative trace sector. The measured 8-by-8
angular cut is changed to the true normalized one-body
oscillators and read by the literal projected SU trace
Hamiltonian; raw signs and jet factorial norms are explicit. -/
noncomputable section
namespace AdS5CFT4.SUSY.GaugeScalarMixed.JetTrace
open GaugeScalarMixed FullMixed
open BigOperators
set_option maxRecDepth 2000
abbrev FFlag:=Bool×Bool×Bool
def flipFlag(f:FFlag):FFlag:=(!f.1,!f.2.1,!f.2.2)
def siteLetter(site r s t:Bool):Label 4 4:=
 if s=t then
   if s=site then .inl (if r=site then 3 else 2) else .inl (if r=site then 1 else 0)
 else if s=site then .inr (if r=site then 1 else 0) else .inr (if r=site then 3 else 2)
def tag(f:FFlag):LPair 4 4:=
 (siteLetter false f.1 f.2.1 f.2.2,siteLetter true f.1 f.2.1 f.2.2)
theorem tag_inj:Function.Injective tag:=by
 rintro ⟨r,s,t⟩ ⟨R,S,T⟩
 cases r<;>cases s<;>cases t<;>cases R<;>cases S<;>cases T<;>decide +kernel
lemma tag_flip(f:FFlag):tag (flipFlag f)=swapLabels (tag f):=by
 rcases f with ⟨r,s,t⟩
 cases r<;>cases s<;>cases t<;>rfl
def scale2:ℂ:=(Real.sqrt 2:ℝ)
def scale6:ℂ:=(Real.sqrt 6:ℝ)
lemma scale2_ne:scale2≠0:=by unfold scale2;exact_mod_cast (Real.sqrt_pos.2 (by norm_num:0<(2:ℝ))).ne'
lemma scale6_ne:scale6≠0:=by unfold scale6;exact_mod_cast (Real.sqrt_pos.2 (by norm_num:0<(6:ℝ))).ne'
def factor(f:FFlag):ℂ:=
 (if f.2.1 && !f.2.2 then -1 else 1) *
  (if f.2.1=f.2.2∧f.1≠f.2.1 then scale6 else scale2)
lemma factor_ne(f:FFlag):factor f≠0:=by
 rcases f with ⟨r,s,t⟩
 cases r<;>cases s<;>cases t<;>simp [factor,scale2_ne,scale6_ne]
lemma factor_flip(f:FFlag):factor (flipFlag f)=koszul (tag f).1 (tag f).2*factor f:=by
 rcases f with ⟨r,s,t⟩
 cases r<;>cases s<;>cases t<;>simp [factor,flipFlag,tag,siteLetter,koszul,odd]
def occ(site:Bool)(f:FFlag):Singleton.Occupation:=
 (Finsupp.single (.inl 0) ((if !f.2.1=site then 1 else 0)+(if !f.2.2=site then 1 else 0)+(if f.1=site then 1 else 0))+
  Finsupp.single (.inr 0) (if f.1=site then 1 else 0),
  (if f.2.1=site then ({2}:Finset (Fin 4)) else ∅)∪(if f.2.2=site then {3} else ∅))
theorem measured_weight(f:FFlag):
 Singleton.gramWeight (occ false f)*Singleton.gramWeight (occ true f)=
 if f.2.1=f.2.2∧f.1≠f.2.1 then 6 else 2:=by
 rcases f with ⟨r,s,t⟩
 cases r<;>cases s<;>cases t<;>
  norm_num [Singleton.gramWeight,Singleton.BI,occ,Fintype.prod_sum_type,Fin.prod_univ_two,Finsupp.add_apply,Finsupp.single_apply]
theorem factor_weight(f:FFlag):
 factor f*factor f=(Singleton.gramWeight (occ false f)*Singleton.gramWeight (occ true f):ℝ):=by
 rw [measured_weight]
 have A:scale2*scale2=2:=by unfold scale2;exact_mod_cast (Real.mul_self_sqrt (by norm_num:0≤(2:ℝ)))
 have B:scale6*scale6=6:=by unfold scale6;exact_mod_cast (Real.mul_self_sqrt (by norm_num:0≤(6:ℝ)))
 rcases f with ⟨r,s,t⟩
 cases r<;>cases s<;>cases t<;>simp [factor,A,B]
def M(f g:FFlag):ℂ:= (jetTable (jetIndex f.1 f.2.1 f.2.2) (jetIndex g.1 g.2.1 g.2.2):ℂ)
def density:LPair 4 4→LPair 4 4→ℂ:=rawDensity tag factor M
def state(N:ℕ)(f:FFlag):Mix 4 4 N:=taggedTrace tag factor f
lemma state_flip(N:ℕ)(f:FFlag):state N (flipFlag f)=state N f:=
 tagged_flip tag factor flipFlag tag_flip factor_flip f
theorem actual_state_H{N:ℕ}(hN:0<N)(f:FFlag):
 Hsu density (state N f)=∑g:FFlag,(M f g+M (flipFlag f) g) • state N g:=by
 unfold density state
 exact tagged_H (J:=FFlag) (K:=4) (L:=4) (N:=N) hN tag tag_inj factor factor_ne flipFlag tag_flip factor_flip M f
lemma state_true(N:ℕ)(s t:Bool):state N (true,s,t)=state N (false,!s,!t):=
 (state_flip N (true,s,t)).symm
def A1(N:ℕ):Mix 4 4 N:=state N (false,true,true)
def A2(N:ℕ):Mix 4 4 N:=state N (false,false,false)
def B1(N:ℕ):Mix 4 4 N:=state N (false,false,true)
def B2(N:ℕ):Mix 4 4 N:=state N (false,true,false)
theorem physical_jet_A1{N:ℕ}(hN:0<N):
 Hsu density (A1 N)=(3:ℂ) • A1 N-(3:ℂ) • A2 N+(3:ℂ) • B1 N+(3:ℂ) • B2 N:=by
 unfold A1 A2 B1 B2
 rw [actual_state_H hN]
 simp only [Fintype.sum_prod_type,Fintype.sum_bool,state_true]
 norm_num [M,flipFlag,jetIndex,jetTable] <;>module
theorem physical_jet_A2{N:ℕ}(hN:0<N):
 Hsu density (A2 N)= -A1 N+(5:ℂ) • A2 N+B1 N+B2 N:=by
 unfold A1 A2 B1 B2
 rw [actual_state_H hN]
 simp only [Fintype.sum_prod_type,Fintype.sum_bool,state_true]
 norm_num [M,flipFlag,jetIndex,jetTable] <;>module
theorem physical_jet_B1{N:ℕ}(hN:0<N):
 Hsu density (B1 N)=A1 N+A2 N+(5:ℂ) • B1 N-B2 N:=by
 unfold A1 A2 B1 B2
 rw [actual_state_H hN]
 simp only [Fintype.sum_prod_type,Fintype.sum_bool,state_true]
 norm_num [M,flipFlag,jetIndex,jetTable] <;>module
theorem physical_jet_B2{N:ℕ}(hN:0<N):
 Hsu density (B2 N)=A1 N+A2 N-B1 N+(5:ℂ) • B2 N:=by
 unfold A1 A2 B1 B2
 rw [actual_state_H hN]
 simp only [Fintype.sum_prod_type,Fintype.sum_bool,state_true]
 norm_num [M,flipFlag,jetIndex,jetTable] <;>module
#print axioms measured_weight
#print axioms factor_weight
#print axioms physical_jet_A1
#print axioms physical_jet_A2
#print axioms physical_jet_B1
#print axioms physical_jet_B2
end AdS5CFT4.SUSY.GaugeScalarMixed.JetTrace
