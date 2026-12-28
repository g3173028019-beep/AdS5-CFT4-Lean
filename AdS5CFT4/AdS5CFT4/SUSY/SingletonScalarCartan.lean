import AdS5CFT4.SUSY.SingletonCyclic

/-! Actual compact SU(4) Cartan and label exchange on the
Bargmann singleton. The physical traceless diagonal and
dilatation suffice to separate any scalar seed from every
other legal occupancy; the outer bonus B is not needed. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton
open Finset

def fNum(a:Fin 4):Op:=fCreate a*fAnnih a
def R(a b:Fin 4):Op:=fCreate a*fAnnih b-(if a=b then (1/4:ℂ) • cTotal else 0)

theorem fNum_read(a:Fin 4)(m:BI→₀ℕ)(s:Finset (Fin 4)):
 fNum a (basis (m,s))=(if a∈s then (1:ℂ) else 0) • basis (m,s):=by
 unfold fNum
 rw [Module.End.mul_apply]
 by_cases h:a∈s
 · rw [fAnnih_basis_present a m s h,map_smul,fCreate_basis,insert_erase h,smul_smul,if_pos h]
   have H:=fermSign_absent a (s.erase a) (notMem_erase a s)
   rcases H.1 with H|H <;>rw [H] <;>simp
 · rw [fAnnih_basis_absent a m s h,map_zero,if_neg h,zero_smul]

def rEig(a:Fin 4)(s:Finset (Fin 4)):ℂ:=(if a∈s then 1 else 0)-(s.card:ℂ)/4

theorem Rdiag_read(a:Fin 4)(m:BI→₀ℕ)(s:Finset (Fin 4)):
 R a a (basis (m,s))=rEig a s • basis (m,s):=by
 unfold R rEig
 rw [if_pos rfl]
 simp only [LinearMap.sub_apply,LinearMap.smul_apply,cTotal_read,smul_smul]
 change fNum a (basis (m,s))-((1/4:ℂ)*(s.card:ℂ)) • basis (m,s)=_
 rw [fNum_read,←sub_smul (if a∈s then (1:ℂ) else 0) ((1/4:ℂ)*(s.card:ℂ)) (basis (m,s))]
 congr 1
 ring

theorem R_swap(a b:Fin 4)(m:BI→₀ℕ)(s:Finset (Fin 4))
 (ha:a∉s)(hb:b∈s):
 R a b (basis (m,s))=
 (fermSign b (s.erase b)*fermSign a (s.erase b)) • basis (m,Insert.insert a (s.erase b)):=by
 have h:a≠b:=fun E=>ha (E.symm ▸ hb)
 unfold R
 rw [if_neg h,LinearMap.sub_apply,LinearMap.zero_apply,sub_zero,Module.End.mul_apply,fAnnih_basis_present b m s hb,
  map_smul,fCreate_basis,smul_smul]

lemma R_swap_sign(a b:Fin 4)(s:Finset (Fin 4))(ha:a∉s)(hb:b∈s):
 fermSign b (s.erase b)*fermSign a (s.erase b)≠0:=
 mul_ne_zero (fermSign_ne _ _ (notMem_erase b s))
  (fermSign_ne _ _ (fun h=>ha (mem_of_mem_erase h)))

def Diag:=Option (Fin 4)
def diagOp:Diag→Op
 | none=>energy
 | some a=>R a a
def diagEig(d:Diag)(t:Occupation):ℂ:=
 match d with
 | none=>dim t.1
 | some a=>rEig a t.2
theorem diag_read(d:Diag)(t:Occupation):
 diagOp d (basis t)=diagEig d t • basis t:=by
 rcases t with ⟨m,s⟩
 cases d with
 | none=>exact energy_read m s
 | some a=>exact Rdiag_read a m s

theorem diag_coord(d:Diag)(t:Occupation):
 (coordinate t).comp (diagOp d)=diagEig d t • coordinate t:=by
 apply basis.ext
 intro s
 simp only [LinearMap.comp_apply,diag_read,map_smul,LinearMap.smul_apply,smul_eq_mul,coord_read]
 by_cases h:s=t
 · subst t;simp
 · simp [h]

lemma dim_zero:dim 0=1:=by simp [dim,na,nb]

lemma dim_one_iff(m:BI→₀ℕ):dim m=1↔m=0:=by
 constructor
 · intro h
   have H:=congrArg Complex.re h
   simp [dim] at H
   have A:na m=0:=by
    have hna:0≤(na m:ℝ):=by positivity
    have hnb:0≤(nb m:ℝ):=by positivity
    have G:(na m:ℝ)=0:=by linarith
    exact_mod_cast G
   have B:nb m=0:=by
    have hna:0≤(na m:ℝ):=by positivity
    have hnb:0≤(nb m:ℝ):=by positivity
    have G:(nb m:ℝ)=0:=by linarith
    exact_mod_cast G
   exact both_zero m A B
 · intro h;rw [h,dim_zero]

theorem scalar_separation(s:Finset (Fin 4))(hs:s.card=2)
 (t:Occupation)(ht:legal t.1 t.2)(hne:(0,s)≠t):
 ∃d:Diag,diagEig d (0,s)≠diagEig d t:=by
 rcases t with ⟨m,u⟩
 by_cases hm:m=0
 · subst m
   have hu:u.card=2:=by simpa [legal,na,nb] using ht
   have hsu:s≠u:=by intro H;apply hne;rw [H]
   obtain ⟨a,ha⟩:∃a:Fin 4,¬(a∈s↔a∈u):=by
    by_contra! H;exact hsu (Finset.ext H)
   refine ⟨some a,?_⟩
   change rEig a s≠rEig a u
   unfold rEig
   by_cases S:a∈s <;>by_cases U:a∈u <;>simp [S,U] at ha
   all_goals norm_num [hs,hu,S,U]
 · refine ⟨none,?_⟩
   change dim 0≠dim m
   rw [dim_zero,ne_comm]
   exact fun h=>hm ((dim_one_iff m).mp h)

#print axioms fNum_read
#print axioms Rdiag_read
#print axioms R_swap
#print axioms diag_coord
#print axioms scalar_separation
end AdS5CFT4.SUSY.Singleton
