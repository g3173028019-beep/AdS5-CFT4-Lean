import AdS5CFT4.Gauge.KasnerConnection
/-! Original frame Riemann operator including the noncoordinate
commutator term and the actual radial/time connection derivatives.
The fully lowered diagonal sectional form is derived, not assumed. -/
noncomputable section
namespace AdS5CFT4.Gauge.Kasner
open Real Finset
open scoped BigOperators
def brSparse(q:ℝ)(Ps:Fin 3→ℝ):I→I→I→ℝ
  | none,some none,some none=>q
  | some none,none,some none=> -q
  | none,some (some i),some (some j)=>if i=j then q else 0
  | some (some i),none,some (some j)=>if i=j then -q else 0
  | some none,some (some i),some (some j)=>if i=j then -Ps i else 0
  | some (some i),some none,some (some j)=>if i=j then Ps i else 0
  | _,_,_=>0
theorem actual_sparse_br(q:ℝ)(Ps:Fin 3→ℝ)(a b c:I):br q Ps a b c=brSparse q Ps a b c:=by
  rw [←actual_torsion]
  cases a <;>cases b <;>cases c <;>simp [omega,brSparse]
  all_goals try (rename_i a b c;cases a <;>cases b <;>cases c)
  all_goals try (rename_i a b;cases a <;>cases b)
  all_goals try (rename_i a;cases a)
  all_goals simp [omega,brSparse]
  all_goals repeat' split_ifs
  all_goals try subst_vars
  all_goals (try simp_all) <;>ring
def curv(q ρ:ℝ)(Ps:Fin 3→ℝ)(a b c d:I):ℝ:=
    omega 0 (Pder q ρ Ps a) b c d-omega 0 (Pder q ρ Ps b) a c d+
    ∑m:I,(omega q Ps b c m*omega q Ps a m d-omega q Ps a c m*omega q Ps b m d-
      brSparse q Ps a b m*omega q Ps m c d)
def lowered(q ρ:ℝ)(Ps:Fin 3→ℝ)(a b c d:I):ℝ:=sign c*curv q ρ Ps a b d c
def physicalCurv(L:ℝ)(p:Fin 3→ℝ)(t z:ℝ)(a b c d:I):ℝ:=
   sign c*(directional L p t z a b d c-directional L p t z b a d c+
    ∑m:I,(omega (q L) (P L p t z) b d m*omega (q L) (P L p t z) a m c-
      omega (q L) (P L p t z) a d m*omega (q L) (P L p t z) b m c-
      br (q L) (P L p t z) a b m*omega (q L) (P L p t z) m d c))
theorem original_curvature {L t z:ℝ}(lp:0<L)(tp:0<t)(zp:0<z)(p:Fin 3→ℝ)(a b c d:I):
    physicalCurv L p t z a b c d=lowered (q L) (rho L t z) (P L p t z) a b c d:=by
  unfold physicalCurv lowered curv
  rw [actual_directional lp tp zp,actual_directional lp tp zp]
  simp_rw [actual_sparse_br]
def extra(ρ:ℝ)(Ps:Fin 3→ℝ):I→I→ℝ
  | some none,some (some i)|some (some i),some none=>Ps i^2-ρ*Ps i
  | some (some i),some (some j)=>if i=j then 0 else Ps i*Ps j
  | _,_=>0
def sectional(q ρ:ℝ)(Ps:Fin 3→ℝ)(a b:I):ℝ:=if a=b then 0 else -q^2+extra ρ Ps a b
def diagCurv(q ρ:ℝ)(Ps:Fin 3→ℝ)(a b c d:I):ℝ:=
  sign a*sign b*sectional q ρ Ps a b*((if a=c ∧ b=d then 1 else 0)-(if a=d ∧ b=c then 1 else 0))
#print axioms original_curvature
end AdS5CFT4.Gauge.Kasner
