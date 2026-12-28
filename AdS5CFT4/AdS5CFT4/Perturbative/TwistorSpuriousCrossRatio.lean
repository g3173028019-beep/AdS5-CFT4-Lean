import AdS5CFT4.Perturbative.TwistorSpuriousTransverse
import AdS5CFT4.Perturbative.DualHexagonWeights
/-! # Actual dual cross ratio on the spurious divisor.
The physical w made from actual interval determinants is equal to
a ratio of four complementary minors of the genuine momentum
twistors. Its approach to one at C02=0 follows from true Plücker,
not merely an externally specified cross-ratio path. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Twistor
open Matrix Finset AdS5CFT4.Perturbative.Dual
open scoped Matrix
abbrev Hex:=Polygon 6
def polygonTw4 (p:Hex):Six:=fun i=>tw4 (actualZ p i.val)
def fourTw4 (a b c d:Z):Matrix (Fin 4) (Fin 4) ℂ:=fun r j=>![tw4 a,tw4 b,tw4 c,tw4 d] j r
theorem fourTw4_det (a b c d:Z):(fourTw4 a b c d).det=fourBracket a b c d:=by
  unfold fourBracket
  have E:fourTw4 a b c d=(fromBlocks (cols a.1 b.1) (cols c.1 d.1)
      (cols a.2 b.2) (cols c.2 d.2)).submatrix
      (finSumFinEquiv (m:=2) (n:=2)).symm (finSumFinEquiv (m:=2) (n:=2)).symm:=by
    ext r j
    fin_cases r <;>fin_cases j <;>rfl
  rw [E,det_submatrix_equiv_self]
theorem actual_C05 (p:Hex):gale (polygonTw4 p) 0 5=
    fourBracket (actualZ p 1) (actualZ p 2) (actualZ p 3) (actualZ p 4):=by
  have E:gale (polygonTw4 p) 0 5=
      (fiveMinor (deleted (polygonTw4 p) 0) 4).det:=by
    calc
      _=gale (polygonTw4 p) 0 ((0:Fin 6).succAbove (4:Fin 5)):=rfl
      _=_:=by rw [gale_deleted];norm_num [cofactor]
  rw [E]
  have H:fiveMinor (deleted (polygonTw4 p) 0) 4=
      fourTw4 (actualZ p 1) (actualZ p 2) (actualZ p 3) (actualZ p 4):=by
    ext r j
    fin_cases j <;>rfl
  rw [H,fourTw4_det]
theorem actual_C23 (p:Hex):gale (polygonTw4 p) 2 3=
    fourBracket (actualZ p 0) (actualZ p 1) (actualZ p 4) (actualZ p 5):=by
  have E:gale (polygonTw4 p) 2 3=
      (fiveMinor (deleted (polygonTw4 p) 2) 2).det:=by
    calc
      _=gale (polygonTw4 p) 2 ((2:Fin 6).succAbove (2:Fin 5)):=rfl
      _=_:=by rw [gale_deleted];norm_num [cofactor]
  rw [E]
  have H:fiveMinor (deleted (polygonTw4 p) 2) 2=
      fourTw4 (actualZ p 0) (actualZ p 1) (actualZ p 4) (actualZ p 5):=by
    ext r j
    fin_cases j <;>rfl
  rw [H,fourTw4_det]
theorem actual_C03 (p:Hex):gale (polygonTw4 p) 0 3=
    fourBracket (actualZ p 1) (actualZ p 2) (actualZ p 4) (actualZ p 5):=by
  have E:gale (polygonTw4 p) 0 3=
      (fiveMinor (deleted (polygonTw4 p) 0) 2).det:=by
    calc
      _=gale (polygonTw4 p) 0 ((0:Fin 6).succAbove (2:Fin 5)):=rfl
      _=_:=by rw [gale_deleted];norm_num [cofactor]
  rw [E]
  have H:fiveMinor (deleted (polygonTw4 p) 0) 2=
      fourTw4 (actualZ p 1) (actualZ p 2) (actualZ p 4) (actualZ p 5):=by
    ext r j
    fin_cases j <;>rfl
  rw [H,fourTw4_det]
theorem actual_C25 (p:Hex):gale (polygonTw4 p) 2 5=
    fourBracket (actualZ p 0) (actualZ p 1) (actualZ p 3) (actualZ p 4):=by
  have E:gale (polygonTw4 p) 2 5=
      (fiveMinor (deleted (polygonTw4 p) 2) 4).det:=by
    calc
      _=gale (polygonTw4 p) 2 ((2:Fin 6).succAbove (4:Fin 5)):=rfl
      _=_:=by rw [gale_deleted];norm_num [cofactor]
  rw [E]
  have H:fiveMinor (deleted (polygonTw4 p) 2) 4=
      fourTw4 (actualZ p 0) (actualZ p 1) (actualZ p 3) (actualZ p 4):=by
    ext r j
    fin_cases j <;>rfl
  rw [H,fourTw4_det]
theorem intervalSymm (p:Hex) (i j:ℕ):intervalDet p i j=intervalDet p j i:=by
  unfold intervalDet
  simp [Matrix.det_fin_two]
  ring
def galeW (z:Six):ℂ:=gale z 0 5*gale z 2 3/(gale z 0 3*gale z 2 5)
theorem actual_w_gale (p:Hex)
    (A₀:angle (p.u 0) (p.u 1)≠0) (A₁:angle (p.u 1) (p.u 2)≠0)
    (A₃:angle (p.u 3) (p.u 4)≠0) (A₄:angle (p.u 4) (p.u 5)≠0)
    (B:intervalDet p 2 5≠0) (C:intervalDet p 4 1≠0):
    hexU p 2=galeW (polygonTw4 p):=by
  change intervalDet p 2 4*intervalDet p 5 1/(intervalDet p 2 5*intervalDet p 4 1)=_
  unfold galeW
  rw [actual_C05,actual_C23,actual_C03,actual_C25,
      actual_fourBracket p (i:=1) (j:=3) (by decide) (by decide),
      actual_fourBracket p (i:=0) (j:=4) (by decide) (by decide),
      actual_fourBracket p (i:=1) (j:=4) (by decide) (by decide),
      actual_fourBracket p (i:=0) (j:=3) (by decide) (by decide)]
  change intervalDet p 2 4*intervalDet p 5 1/(intervalDet p 2 5*intervalDet p 4 1)=
    ((angle (p.u 1) (p.u 2)*angle (p.u 3) (p.u 4)*intervalDet p 4 2)*
      (angle (p.u 0) (p.u 1)*angle (p.u 4) (p.u 5)*intervalDet p 5 1))/
    ((angle (p.u 1) (p.u 2)*angle (p.u 4) (p.u 5)*intervalDet p 5 2)*
      (angle (p.u 0) (p.u 1)*angle (p.u 3) (p.u 4)*intervalDet p 4 1))
  rw [intervalSymm p 4 2,intervalSymm p 5 2]
  field_simp [A₀,A₁,A₃,A₄,B,C]
theorem actual_w_spurious (z:Six) (P:(pivot z).det≠0) (Z:gale z 0 2=0)
    (A:gale z 0 3≠0) (B:gale z 2 5≠0):galeW z=1:=by
  have E:=actual_gale_plucker z P 0 2 3 5
  rw [Z,zero_mul,zero_sub] at E
  have F:=eq_neg_of_add_eq_zero_right E
  rw [neg_neg] at F
  unfold galeW
  rw [F,div_self (mul_ne_zero A B)]
theorem actual_hex_w_spurious (p:Hex) (P:(pivot (polygonTw4 p)).det≠0) (Z:gale (polygonTw4 p) 0 2=0)
    (R:isolated02 (polygonTw4 p))
    (A₀:angle (p.u 0) (p.u 1)≠0) (A₁:angle (p.u 1) (p.u 2)≠0)
    (A₃:angle (p.u 3) (p.u 4)≠0) (A₄:angle (p.u 4) (p.u 5)≠0)
    (B:intervalDet p 2 5≠0) (C:intervalDet p 4 1≠0):hexU p 2=1:=by
  rw [actual_w_gale p A₀ A₁ A₃ A₄ B C]
  exact actual_w_spurious _ P Z (R 0 3 (by decide) (by decide) (by decide))
    (R 2 5 (by decide) (by decide) (by decide))
end AdS5CFT4.Perturbative.Twistor
#print axioms AdS5CFT4.Perturbative.Twistor.actual_hex_w_spurious
