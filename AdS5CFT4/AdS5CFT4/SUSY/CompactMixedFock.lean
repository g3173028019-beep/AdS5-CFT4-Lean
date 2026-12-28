import AdS5CFT4.SUSY.DerivativeFermionWeightedAdjoint
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Data.Finsupp.Order
/-! Exact finite-color SU(1|1) sector, one complex scalar Z and
one polarized adjoint gaugino Ψ. Algebraic super-Bargmann Fock =
finite-support polynomials in commuting scalar entries with
literal exterior-valued coefficients. No degree cutoff.
All bosonic and fermionic entry contractions are actual linear
operators on every finite polynomial. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed
abbrev Color(N:ℕ):=Fin N×Fin N
abbrev Occ(N:ℕ):=Color N→₀ℕ
abbrev F(N:ℕ):=DerivativeFermion.Fock 1 N
abbrev Mix(N:ℕ):=Occ N→₀F N
abbrev Op(N:ℕ):=Module.End ℂ (Mix N)
def mode{N:ℕ}(p:Color N):DerivativeFermion.Mode 1 N:=(0,p.1,p.2)
def up{N:ℕ}(p:Color N)(t:Occ N):Occ N:=t+Finsupp.single p 1
def dn{N:ℕ}(p:Color N)(t:Occ N):Occ N:=t-Finsupp.single p 1
def BC{N:ℕ}(p:Color N):Op N:=Finsupp.lsum ℂ (fun t=>Finsupp.lsingle (up p t))
def BA{N:ℕ}(p:Color N):Op N:=Finsupp.lsum ℂ (fun t=>(t p:ℂ) • Finsupp.lsingle (dn p t))
def FC{N:ℕ}(p:Color N):Op N:=Finsupp.lsum ℂ (fun t=>(Finsupp.lsingle t).comp (DerivativeFermion.C (mode p)))
def FA{N:ℕ}(p:Color N):Op N:=Finsupp.lsum ℂ (fun t=>(Finsupp.lsingle t).comp (DerivativeFermion.A (mode p)))
lemma BC_single{N:ℕ}(p:Color N)(t:Occ N)(u:F N):
 BC p (Finsupp.single t u)=Finsupp.single (up p t) u:=by rw [BC,Finsupp.lsum_single];rfl
lemma BA_single{N:ℕ}(p:Color N)(t:Occ N)(u:F N):
 BA p (Finsupp.single t u)=(t p:ℂ) • Finsupp.single (dn p t) u:=by rw [BA,Finsupp.lsum_single];rfl
lemma FC_single{N:ℕ}(p:Color N)(t:Occ N)(u:F N):
 FC p (Finsupp.single t u)=Finsupp.single t (DerivativeFermion.C (mode p) u):=by rw [FC,Finsupp.lsum_single];rfl
lemma FA_single{N:ℕ}(p:Color N)(t:Occ N)(u:F N):
 FA p (Finsupp.single t u)=Finsupp.single t (DerivativeFermion.A (mode p) u):=by rw [FA,Finsupp.lsum_single];rfl
lemma up_read{N:ℕ}(p q:Color N)(t:Occ N):(up p t) q=t q+(if p=q then 1 else 0):=by
 simp [up,Finsupp.single_apply,eq_comm]
lemma dn_read{N:ℕ}(p q:Color N)(t:Occ N):(dn p t) q=t q-(if p=q then 1 else 0):=by
 simp [dn,Finsupp.single_apply,Finsupp.tsub_apply,eq_comm]
lemma dn_up{N:ℕ}(p:Color N)(t:Occ N):dn p (up p t)=t:=by
 ext q
 rw [dn_read,up_read]
 omega
lemma up_dn{N:ℕ}(p:Color N)(t:Occ N)(h:0<t p):up p (dn p t)=t:=by
 ext q
 rw [up_read,dn_read]
 by_cases E:p=q <;>simp [E] at * <;>omega
lemma dn_up_comm{N:ℕ}(p q:Color N)(h:p≠q)(t:Occ N):
 dn p (up q t)=up q (dn p t):=by
 ext r
 rw [dn_read,up_read,up_read,dn_read]
 by_cases E:p=r <;>by_cases H:q=r <;>simp [E,H] at *
theorem actual_CCR{N:ℕ}(p q:Color N):
 BA p*BC q-BC q*BA p=if p=q then 1 else 0:=by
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
theorem cross_CA{N:ℕ}(p q:Color N):BC p*FA q=FA q*BC p:=by
 apply Finsupp.lhom_ext;intro t u
 simp [Module.End.mul_apply,BC_single,FA_single]
theorem cross_BAFC{N:ℕ}(p q:Color N):BA p*FC q=FC q*BA p:=by
 apply Finsupp.lhom_ext;intro t u
 simp [Module.End.mul_apply,BA_single,FC_single,map_smul]
theorem cross_BAFA{N:ℕ}(p q:Color N):BA p*FA q=FA q*BA p:=by
 apply Finsupp.lhom_ext;intro t u
 simp [Module.End.mul_apply,BA_single,FA_single,map_smul]
theorem cross_BCFC{N:ℕ}(p q:Color N):BC p*FC q=FC q*BC p:=by
 apply Finsupp.lhom_ext;intro t u
 simp [Module.End.mul_apply,BC_single,FC_single]
#print axioms actual_CCR
#print axioms cross_CA
#print axioms cross_BAFC
end AdS5CFT4.SUSY.CompactMixed
