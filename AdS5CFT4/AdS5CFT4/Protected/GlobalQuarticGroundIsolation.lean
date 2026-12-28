import AdS5CFT4.Moduli.GlobalKGNorm
import AdS5CFT4.Moduli.GlobalKGAngularRank
/-! Exact isolation of the first two-particle state of the selected
single, real canonical scalar in the free positive-energy even
Fock sector. Includes the actual complete S³ scalar harmonic
multiplicity of each l. The full IIB multi-species/interaction
sector may of course have other states at the same energy. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalQuartic
open AdS5CFT4.Moduli.GlobalKG

structure Quantum where
 l:ℕ
 n:ℕ
 angular:Fin ((l+1)^2)

def ground:Quantum:=⟨0,0,0⟩
def excitation(q:Quantum):ℕ:=q.l+2*q.n
def qEnergy(d:ℝ)(q:Quantum):ℝ:=omega d q.l q.n
def totalEnergy(d:ℝ)(s:List Quantum):ℝ:=(s.map (qEnergy d)).sum
def totalExcitation(s:List Quantum):ℕ:=(s.map excitation).sum

theorem actual_harmonic_labels(l:ℕ):
 Module.finrank ℂ (AdS5CFT4.Moduli.GlobalKG.Angular.Harmonic l)=Fintype.card (Fin ((l+1)^2)):=by
 rw [AdS5CFT4.Moduli.GlobalKG.Angular.angular_multiplicity,Fintype.card_fin]

theorem energy_exact(d:ℝ)(s:List Quantum):
 totalEnergy d s=(s.length:ℝ)*d+totalExcitation s:=by
 induction s with
 | nil=>simp [totalEnergy,totalExcitation]
 | cons q s ih=>
   unfold totalEnergy totalExcitation at *
   simp only [List.map_cons,List.length_cons,List.sum_cons,Nat.cast_add,Nat.cast_one]
   rw [ih]
   unfold qEnergy excitation omega
   push_cast
   ring

lemma excitation_zero(q:Quantum)(h:excitation q=0):q=ground:=by
 rcases q with ⟨l,n,a⟩
 change l+2*n=0 at h
 have L:l=0:=by omega
 have N:n=0:=by omega
 subst l;subst n
 have A:a=(0:Fin ((0+1)^2)):=Fin.ext (by have P:=a.isLt;omega)
 subst a
 rfl

lemma all_ground(s:List Quantum)(h:totalExcitation s=0):∀q∈s,q=ground:=by
 induction s with
 | nil=>simp
 | cons a s ih=>
   have E:excitation a+totalExcitation s=0:=h
   intro q hq
   simp only [List.mem_cons] at hq
   rcases hq with rfl|hmem
   · exact excitation_zero q (by omega)
   · exact ih (by omega) q hmem

/-- In the actual even-particle scalar-mode occupation sector, the
only state of energy 2Δ is the two-quanta ground pair. This is an
exact spectral isolation within the selected regular free tower;
ordinary perturbation theory in that sector is an independent input. -/
theorem unique_even_pair {d:ℝ}(hd:2≤d)(s:List Quantum)(he:s.length%2=0)
 (hE:totalEnergy d s=2*d):s=[ground,ground]:=by
 have E:=energy_exact d s
 rw [hE] at E
 have K:0≤(totalExcitation s:ℝ):=by positivity
 have L:s.length≤2:=by
   by_contra H
   have T:3≤s.length:=by omega
   have R:(3:ℝ)≤s.length:=by exact_mod_cast T
   nlinarith [show 0<d by linarith]
 have P:s.length≠0:=by
   intro h
   have Q:s=[]:=List.length_eq_zero_iff.mp h
   rw [Q] at hE
   simp [totalEnergy] at hE
   linarith
 have M:s.length=2:=by omega
 have X:totalExcitation s=0:=by
   rw [M] at E
   norm_num at E
   exact E
 have G:=all_ground s X
 rcases s with _|⟨a,s⟩
 · simp at M
 rcases s with _|⟨b,s⟩
 · simp at M
 have S:s=[]:=by
   have K:s.length=0:=by simpa using M
   exact List.length_eq_zero_iff.mp K
 subst s
 rw [G a (by simp),G b (by simp)]

#print axioms actual_harmonic_labels
#print axioms unique_even_pair
end AdS5CFT4.Protected.GlobalQuartic
