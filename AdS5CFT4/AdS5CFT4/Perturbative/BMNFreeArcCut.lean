import Mathlib.GroupTheory.Perm.List
import Mathlib.Data.List.Rotate

/-! Exact cyclic-word surgery for the free double-line cut.
A single transposition of incoming links of a genuine parent
cycle partitions its cyclic ordering into two contiguous
daughter arcs. Conversely every such cut gives exactly that
transposition. This is the geometric reason a vacuum trace
must be a contiguous block of Zs at maximal color power. -/
namespace AdS5CFT4.Perturbative.BMNFreeSplit
open Equiv Equiv.Perm List
variable {α:Type*}[DecidableEq α]

theorem swap_braid {a b c:α}(A:a≠b)(B:a≠c)(C:c≠b):
    Equiv.swap a c*Equiv.swap c b=Equiv.swap a b*Equiv.swap a c:=by
  rw [mul_swap_eq_swap_mul]
  simp [Equiv.swap_apply_def,A,A.symm,B,B.symm,C,C.symm]

theorem list_form_cut (a:α)(A:List α)(b:α)(B:List α)
    (N:((a::A)++(b::B)).Nodup):
    ((a::A)++(b::B)).formPerm=Equiv.swap a b*((a::A).formPerm*(b::B).formPerm):=by
  induction A generalizing a with
  | nil=>simp
  | cons c A ih =>
    have H:(a::c::(A++b::B)).Nodup:=by simpa using N
    obtain ⟨Ha,Hc⟩:=List.nodup_cons.mp H
    have AB:a≠b:=fun E=>Ha (by simp [E])
    have AC:a≠c:=fun E=>Ha (by simp [E])
    have CB:c≠b:=fun E=>(List.nodup_cons.mp Hc).1 (by simp [E])
    simp only [List.cons_append,List.formPerm_cons_cons]
    have E:=ih c (by simpa using Hc)
    rw [List.cons_append] at E
    change Equiv.swap a c*(c::(A++b::B)).formPerm=
      Equiv.swap a b*(Equiv.swap a c*(c::A).formPerm*(b::B).formPerm)
    rw [E]
    simp only [←mul_assoc]
    rw [swap_braid AB AC CB]

theorem cut_list_exact (a:α)(A:List α)(b:α)(B:List α)
    (N:((a::A)++(b::B)).Nodup):
    Equiv.swap a b*((a::A)++(b::B)).formPerm=(a::A).formPerm*(b::B).formPerm:=by
  rw [list_form_cut a A b B N,swap_mul_self_mul]

theorem exists_segment_of_mem (l:List α)(a:α)(H:a∈l):
    ∃A B:List α,l=A++a::B:=by
  induction l with
  | nil=>simp at H
  | cons x xs ih=>
    rcases List.mem_cons.mp H with E|E
    · subst x;exact ⟨[],xs,rfl⟩
    · obtain ⟨A,B,H⟩:=ih E
      exact ⟨x::A,B,by rw [H,List.cons_append]⟩

theorem actual_cut_two_arcs (l:List α)(N:l.Nodup){a b:α}(A:a∈l)(B:b∈l)(D:a≠b):
    ∃u v:List α,
      l ~r ((a::u)++(b::v)) ∧ ((a::u)++(b::v)).Nodup ∧
      Equiv.swap a b*l.formPerm=(a::u).formPerm*(b::v).formPerm:=by
  obtain ⟨pre,post,E⟩:=exists_segment_of_mem l a A
  have R:l ~r ((a::post)++pre):=by rw [E];exact List.isRotated_append
  have K:((a::post)++pre).Nodup:=R.nodup_iff.mp N
  have H:b∈(post++pre):=by
    have C:b∈((a::post)++pre):=R.mem_iff.mp B
    simpa [List.cons_append,D.symm] using C
  obtain ⟨u,v,U⟩:=exists_segment_of_mem (post++pre) b H
  refine ⟨u,v,?_,?_,?_⟩
  · simpa only [List.cons_append,←U] using R
  · simpa only [List.cons_append,←U] using K
  · have J:((a::u)++(b::v)).Nodup:=by simpa only [List.cons_append,←U] using K
    have V:l.formPerm=((a::u)++(b::v)).formPerm:=
      List.formPerm_eq_of_isRotated N (by simpa only [List.cons_append,←U] using R)
    rw [V]
    exact cut_list_exact a u b v J

#print axioms list_form_cut
#print axioms actual_cut_two_arcs
end AdS5CFT4.Perturbative.BMNFreeSplit
