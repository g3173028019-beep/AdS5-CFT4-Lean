import AdS5CFT4.SUSY.DerivativeFermionWeightedAdjoint
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Data.Finsupp.Order
/-! Arbitrary numbers of marked even and odd singleton letter types, at
arbitrary finite color. Generalize the compact one-even/one-odd
finite-support mixed Fock to any finite mode cutoff; bosonic coordinates
carry actual polynomial monomial occupancy, odd coordinates are the
actual Grassmann exterior algebra, not a commuting approximation.
The older CompactMixed physical specialization is left immutable. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.FullMixed
abbrev Color(B N:ℕ):=Fin B×Fin N×Fin N
abbrev Occ(B N:ℕ):=Color B N→₀ℕ
abbrev F(L N:ℕ):=DerivativeFermion.Fock L N
abbrev Odd(L N:ℕ):=DerivativeFermion.Mode L N
abbrev Mix(B L N:ℕ):=Occ B N→₀F L N
abbrev Op(B L N:ℕ):=Module.End ℂ (Mix B L N)
def up{B N:ℕ}(p:Color B N)(t:Occ B N):Occ B N:=t+Finsupp.single p 1
def dn{B N:ℕ}(p:Color B N)(t:Occ B N):Occ B N:=t-Finsupp.single p 1
def BC{B L N:ℕ}(p:Color B N):Op B L N:=Finsupp.lsum ℂ (fun t=>Finsupp.lsingle (up p t))
def BA{B L N:ℕ}(p:Color B N):Op B L N:=Finsupp.lsum ℂ (fun t=>(t p:ℂ) • Finsupp.lsingle (dn p t))
def FCraw{B L N:ℕ}(p:Odd L N):Op B L N:=Finsupp.lsum ℂ (fun t=>(Finsupp.lsingle t).comp (DerivativeFermion.C p))
def FAraw{B L N:ℕ}(p:Odd L N):Op B L N:=Finsupp.lsum ℂ (fun t=>(Finsupp.lsingle t).comp (DerivativeFermion.A p))
lemma BC_single{B L N:ℕ}(p:Color B N)(t:Occ B N)(u:F L N):
 BC p (Finsupp.single t u)=Finsupp.single (up p t) u:=by rw [BC,Finsupp.lsum_single];rfl
lemma BA_single{B L N:ℕ}(p:Color B N)(t:Occ B N)(u:F L N):
 BA p (Finsupp.single t u)=(t p:ℂ) • Finsupp.single (dn p t) u:=by rw [BA,Finsupp.lsum_single];rfl
lemma FCraw_single{B L N:ℕ}(p:Odd L N)(t:Occ B N)(u:F L N):
 FCraw (B:=B) p (Finsupp.single t u)=Finsupp.single t (DerivativeFermion.C p u):=by rw [FCraw,Finsupp.lsum_single];rfl
lemma FAraw_single{B L N:ℕ}(p:Odd L N)(t:Occ B N)(u:F L N):
 FAraw (B:=B) p (Finsupp.single t u)=Finsupp.single t (DerivativeFermion.A p u):=by rw [FAraw,Finsupp.lsum_single];rfl
lemma up_read{B N:ℕ}(p q:Color B N)(t:Occ B N):(up p t) q=t q+(if p=q then 1 else 0):=by
 simp [up,Finsupp.single_apply,eq_comm]
lemma dn_read{B N:ℕ}(p q:Color B N)(t:Occ B N):(dn p t) q=t q-(if p=q then 1 else 0):=by
 simp [dn,Finsupp.single_apply,Finsupp.tsub_apply,eq_comm]
lemma dn_up{B N:ℕ}(p:Color B N)(t:Occ B N):dn p (up p t)=t:=by
 ext q
 rw [dn_read,up_read]
 omega
lemma up_dn{B N:ℕ}(p:Color B N)(t:Occ B N)(h:0<t p):up p (dn p t)=t:=by
 ext q
 rw [up_read,dn_read]
 by_cases E:p=q <;>simp [E] at * <;>omega
lemma dn_up_comm{B N:ℕ}(p q:Color B N)(h:p≠q)(t:Occ B N):
 dn p (up q t)=up q (dn p t):=by
 ext r
 rw [dn_read,up_read,up_read,dn_read]
 by_cases E:p=r <;>by_cases H:q=r <;>simp [E,H] at *
theorem actual_CCR{B L N:ℕ}(p q:Color B N):
 BA (L:=L) p*BC q-BC q*BA p=if p=q then 1 else 0:=by
 apply Finsupp.lhom_ext
 intro t u
 simp only [LinearMap.sub_apply,Module.End.mul_apply,BC_single,BA_single,map_smul]
 by_cases E:p=q
 · subst q
   simp only [if_pos rfl,Module.End.one_apply,dn_up,up_read,Nat.cast_add,Nat.cast_one]
   by_cases h:t p=0
   · simp [h]
   · rw [up_dn p t (Nat.pos_of_ne_zero h),add_smul]
     simp
 · simp [E,up_read,Ne.symm E,dn_up_comm p q E]
theorem cross_CA{B L N:ℕ}(p:Color B N)(q:Odd L N):BC p*FAraw q=FAraw q*BC p:=by
 apply Finsupp.lhom_ext;intro t u
 simp [Module.End.mul_apply,BC_single,FAraw_single]
theorem cross_BAFC{B L N:ℕ}(p:Color B N)(q:Odd L N):BA p*FCraw q=FCraw q*BA p:=by
 apply Finsupp.lhom_ext;intro t u
 simp [Module.End.mul_apply,BA_single,FCraw_single,map_smul]
theorem cross_BAFA{B L N:ℕ}(p:Color B N)(q:Odd L N):BA p*FAraw q=FAraw q*BA p:=by
 apply Finsupp.lhom_ext;intro t u
 simp [Module.End.mul_apply,BA_single,FAraw_single,map_smul]
theorem cross_BCFC{B L N:ℕ}(p:Color B N)(q:Odd L N):BC p*FCraw q=FCraw q*BC p:=by
 apply Finsupp.lhom_ext;intro t u
 simp [Module.End.mul_apply,BC_single,FCraw_single]
theorem actual_CAR{B L N:ℕ}(p q:Odd L N):
 FAraw (B:=B) p*FCraw q+FCraw q*FAraw p=DerivativeFermion.δ p q • (1:Op B L N):=by
 apply Finsupp.lhom_ext;intro t u
 simp only [LinearMap.add_apply,LinearMap.smul_apply,Module.End.one_apply,Module.End.mul_apply,FAraw_single,FCraw_single]
 rw [←Finsupp.single_add]
 change Finsupp.single t (DerivativeFermion.A p (DerivativeFermion.χ q*u)+DerivativeFermion.χ q*DerivativeFermion.A p u)=_
 rw [DerivativeFermion.car_mul,sub_add_cancel]
 exact map_smul (Finsupp.lsingle t) _ _
theorem odd_creation_swap{B L N:ℕ}(p q:Odd L N):
 FCraw (B:=B) p*FCraw q= -(FCraw q*FCraw p):=by
 apply Finsupp.lhom_ext;intro t u
 simp only [LinearMap.neg_apply,Module.End.mul_apply,FCraw_single]
 change Finsupp.single t (DerivativeFermion.χ p*(DerivativeFermion.χ q*u))= -Finsupp.single t (DerivativeFermion.χ q*(DerivativeFermion.χ p*u))
 rw [←mul_assoc,DerivativeFermion.letter_swap p q,neg_mul,mul_assoc,Finsupp.single_neg]
lemma BC_commute{B L N:ℕ}(p q:Color B N):
 BC (L:=L) p*BC q=BC q*BC p:=by
 apply Finsupp.lhom_ext;intro t u
 simp only [Module.End.mul_apply,BC_single,up]
 rw [add_right_comm]
#print axioms actual_CAR
#print axioms odd_creation_swap
#print axioms actual_CCR
#print axioms cross_CA
#print axioms cross_BAFC
end AdS5CFT4.SUSY.FullMixed
