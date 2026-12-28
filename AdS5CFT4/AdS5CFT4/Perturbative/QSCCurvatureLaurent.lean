import AdS5CFT4.Perturbative.QSCCurvatureSource
import Mathlib.Tactic.NormNum

/-! Finite Laurent coefficient lists for the six actual regularized
curvature terms. These are checked polynomial identities, not
numerical Fourier fits. Keep the Bessel Laurent factors as
independent variables a,b so the entire finite-g constant mode
can be read from their true measured Fourier moments. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Curvature

structure Term where
  c:ℂ
  k:ℤ
  l:ℤ
  ak:ℕ
  bk:ℕ

def Term.eval (m:Term)(x y a b:ℂ):ℂ:=m.c*x^m.k*y^m.l*a^m.ak*b^m.bk
def total(ms:List Term)(x y a b:ℂ):ℂ:=(ms.map (fun t=>t.eval x y a b)).sum

def part1(u v:ℂ):List Term:=[
  ⟨8*u^2*(u + v), -2, -2, 0, 0⟩,
  ⟨-8*u^2*(u + v), -2, 0, 0, 0⟩,
  ⟨8*u^2*(u + v), 0, -2, 0, 0⟩,
  ⟨-8*u^2*(u + v), 0, 0, 0, 0⟩,
  ⟨-8*u^2*(u + v), 1, -3, 0, 0⟩,
  ⟨8*u^2*(u + v), 1, -1, 0, 0⟩]

def part2(u v:ℂ):List Term:=[
  ⟨8*u, -3, -3, 1, 1⟩,
  ⟨-8*u, -3, -1, 1, 1⟩,
  ⟨-8*v, -1, -3, 1, 1⟩,
  ⟨-8*u, -1, -1, 1, 1⟩,
  ⟨8*(u + v), -1, 1, 1, 1⟩,
  ⟨8*(u + v), 1, -1, 1, 1⟩,
  ⟨-8*u, 1, 1, 1, 1⟩,
  ⟨-8*v, 1, 3, 1, 1⟩,
  ⟨-8*u, 3, 1, 1, 1⟩,
  ⟨8*u, 3, 3, 1, 1⟩]

def part3(u v:ℂ):List Term:=[
  ⟨4*(u + v), 1, -3, 0, 2⟩,
  ⟨-4*(u + v), 1, -1, 0, 2⟩,
  ⟨-4*(u + v), 1, 1, 0, 2⟩,
  ⟨4*(u + v), 1, 3, 0, 2⟩,
  ⟨-8*u, 3, -3, 0, 2⟩,
  ⟨8*u, 3, -1, 0, 2⟩,
  ⟨8*u, 3, 1, 0, 2⟩,
  ⟨-8*u, 3, 3, 0, 2⟩]

def part4(u v:ℂ):List Term:=[
  ⟨-8*u^2, 0, -3, 0, 1⟩,
  ⟨-24*u^2, 0, -1, 0, 1⟩,
  ⟨24*u^2, 0, 1, 0, 1⟩,
  ⟨8*u^2, 0, 3, 0, 1⟩,
  ⟨16*u^2, 1, -2, 0, 1⟩,
  ⟨-16*u^2, 1, 2, 0, 1⟩,
  ⟨16*u^2, 2, -3, 0, 1⟩,
  ⟨-16*u^2, 2, 3, 0, 1⟩,
  ⟨-16*u^2, 3, -2, 0, 1⟩,
  ⟨16*u^2, 3, 2, 0, 1⟩]

def part5(u v:ℂ):List Term:=[
  ⟨8*u*(u - v), 0, -1, 0, 1⟩,
  ⟨-8*u*(u - v), 0, 1, 0, 1⟩,
  ⟨-8*u*(u - v), 1, -2, 0, 1⟩,
  ⟨8*u*(u - v), 1, 2, 0, 1⟩,
  ⟨8*u*(u - v), 2, -1, 0, 1⟩,
  ⟨-8*u*(u - v), 2, 1, 0, 1⟩]

def part6(u v:ℂ):List Term:=[
  ⟨4*(u - v), -1, 1, 2, 0⟩,
  ⟨-4*(u - v), -1, 3, 2, 0⟩,
  ⟨4*(u - v), 1, 1, 2, 0⟩,
  ⟨-4*(u - v), 1, 3, 2, 0⟩]

theorem actual_part1(u v a b x y:ℂ)(X:x≠0)(Y:y≠0):
    P1 u v x y=total (part1 u v) x y a b:=by
  simp [P1,total,part1,Term.eval,zpow_neg]
  field_simp [X,Y] <;> ring

theorem actual_part2(u v a b x y:ℂ)(X:x≠0)(Y:y≠0):
    P2 u v a b x y=total (part2 u v) x y a b:=by
  simp [P2,total,part2,Term.eval,zpow_neg]
  field_simp [X,Y] <;> ring

theorem actual_part3(u v a b x y:ℂ)(X:x≠0)(Y:y≠0):
    P3 u v b x y=total (part3 u v) x y a b:=by
  simp [P3,total,part3,Term.eval,zpow_neg]
  field_simp [X,Y] <;> ring

theorem actual_part4(u v a b x y:ℂ)(X:x≠0)(Y:y≠0):
    P4 u b x y=total (part4 u v) x y a b:=by
  simp [P4,total,part4,Term.eval,zpow_neg]
  field_simp [X,Y] <;> ring

theorem actual_part5(u v a b x y:ℂ)(X:x≠0)(Y:y≠0):
    P5 u v b x y=total (part5 u v) x y a b:=by
  simp [P5,total,part5,Term.eval,zpow_neg]
  field_simp [X,Y] <;> ring

theorem actual_part6(u v a b x y:ℂ)(X:x≠0)(Y:y≠0):
    P6 u v a x y=total (part6 u v) x y a b:=by
  simp [P6,total,part6,Term.eval,zpow_neg]
  field_simp [X,Y] <;> ring

def allTerms(u v:ℂ):List Term:=
  part1 u v++part2 u v++part3 u v++part4 u v++part5 u v++part6 u v

theorem actual_all_terms(u v a b x y:ℂ)(X:x≠0)(Y:y≠0):
    regular u v a b x y=total (allTerms u v) x y a b:=by
  unfold regular allTerms
  rw [actual_part1 u v a b x y X Y,actual_part2 u v a b x y X Y,
    actual_part3 u v a b x y X Y,actual_part4 u v a b x y X Y,
    actual_part5 u v a b x y X Y,actual_part6 u v a b x y X Y]
  simp [total,List.map_append,List.sum_append]
  ring

def weakTerms:List Term:=[
  ⟨8, -4, -4, 0, 0⟩,
  ⟨-8, -4, -2, 0, 0⟩,
  ⟨4, -3, 1, 0, 0⟩,
  ⟨-4, -3, 3, 0, 0⟩,
  ⟨4, -1, 1, 0, 0⟩,
  ⟨-4, -1, 3, 0, 0⟩,
  ⟨-8, 0, -4, 0, 0⟩,
  ⟨8, 0, 2, 0, 0⟩,
  ⟨4, 1, -5, 0, 0⟩,
  ⟨-4, 1, -3, 0, 0⟩,
  ⟨4, 1, -1, 0, 0⟩,
  ⟨-4, 1, 1, 0, 0⟩,
  ⟨16, 2, -4, 0, 0⟩,
  ⟨8, 2, -2, 0, 0⟩,
  ⟨-16, 2, 0, 0, 0⟩,
  ⟨-8, 2, 2, 0, 0⟩,
  ⟨-8, 3, -5, 0, 0⟩,
  ⟨-8, 3, -3, 0, 0⟩,
  ⟨8, 3, -1, 0, 0⟩,
  ⟨8, 3, 1, 0, 0⟩]

theorem actual_weak_terms(x y:ℂ)(X:x≠0)(Y:y≠0):
    regular 1 0 x⁻¹ y⁻¹ x y=total weakTerms x y 0 0:=by
  unfold regular P1 P2 P3 P4 P5 P6 total weakTerms
  simp [Term.eval,zpow_neg]
  field_simp [X,Y] <;> ring

def weakMomentTerms:List Term:=[
  ⟨8, -6, -4, 0, 0⟩,
  ⟨-8, -6, -2, 0, 0⟩,
  ⟨-16, -5, -5, 0, 0⟩,
  ⟨16, -5, -1, 0, 0⟩,
  ⟨4, -5, 1, 0, 0⟩,
  ⟨-4, -5, 3, 0, 0⟩,
  ⟨8, -4, -6, 0, 0⟩,
  ⟨24, -4, -4, 0, 0⟩,
  ⟨-24, -4, -2, 0, 0⟩,
  ⟨-16, -4, 0, 0, 0⟩,
  ⟨8, -4, 4, 0, 0⟩,
  ⟨-16, -3, -5, 0, 0⟩,
  ⟨20, -3, -1, 0, 0⟩,
  ⟨16, -3, 1, 0, 0⟩,
  ⟨-16, -3, 3, 0, 0⟩,
  ⟨-4, -3, 5, 0, 0⟩,
  ⟨-8, -2, -2, 0, 0⟩,
  ⟨-16, -2, 0, 0, 0⟩,
  ⟨8, -2, 2, 0, 0⟩,
  ⟨16, -2, 4, 0, 0⟩,
  ⟨20, -1, -5, 0, 0⟩,
  ⟨12, -1, -3, 0, 0⟩,
  ⟨8, -1, -1, 0, 0⟩,
  ⟨-4, -1, 1, 0, 0⟩,
  ⟨-32, -1, 3, 0, 0⟩,
  ⟨-4, -1, 5, 0, 0⟩,
  ⟨-16, 0, -6, 0, 0⟩,
  ⟨-16, 0, -4, 0, 0⟩,
  ⟨-16, 0, 0, 0, 0⟩,
  ⟨32, 0, 2, 0, 0⟩,
  ⟨16, 0, 4, 0, 0⟩,
  ⟨4, 1, -7, 0, 0⟩,
  ⟨-12, 1, -5, 0, 0⟩,
  ⟨-48, 1, -3, 0, 0⟩,
  ⟨32, 1, -1, 0, 0⟩,
  ⟨32, 1, 1, 0, 0⟩,
  ⟨-8, 1, 3, 0, 0⟩,
  ⟨24, 2, -6, 0, 0⟩,
  ⟨96, 2, -4, 0, 0⟩,
  ⟨32, 2, -2, 0, 0⟩,
  ⟨-96, 2, 0, 0, 0⟩,
  ⟨-48, 2, 2, 0, 0⟩,
  ⟨-8, 2, 4, 0, 0⟩,
  ⟨-8, 3, -7, 0, 0⟩,
  ⟨-68, 3, -5, 0, 0⟩,
  ⟨-84, 3, -3, 0, 0⟩,
  ⟨52, 3, -1, 0, 0⟩,
  ⟨84, 3, 1, 0, 0⟩,
  ⟨24, 3, 3, 0, 0⟩,
  ⟨16, 4, -6, 0, 0⟩,
  ⟨48, 4, -4, 0, 0⟩,
  ⟨8, 4, -2, 0, 0⟩,
  ⟨-48, 4, 0, 0, 0⟩,
  ⟨-24, 4, 2, 0, 0⟩,
  ⟨-8, 5, -5, 0, 0⟩,
  ⟨-8, 5, -3, 0, 0⟩,
  ⟨8, 5, -1, 0, 0⟩,
  ⟨8, 5, 1, 0, 0⟩]

theorem actual_weak_moment_terms(x y:ℂ)(X:x≠0)(Y:y≠0):
    regular 1 0 x⁻¹ y⁻¹ x y*(x+x⁻¹-y-y⁻¹)^2=total weakMomentTerms x y 0 0:=by
  rw [actual_weak_terms x y X Y]
  unfold total weakTerms weakMomentTerms
  simp [Term.eval,zpow_neg]
  field_simp [X,Y] <;> ring

#print axioms actual_all_terms
#print axioms actual_weak_moment_terms
end AdS5CFT4.Perturbative.QSC.Curvature
