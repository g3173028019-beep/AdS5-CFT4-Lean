import AdS5CFT4.Protected.StressTensorNormalization
import AdS5CFT4.Protected.FourPointCrossing

/-! # Same spacetime cross-ratios for the measured boundary 2222 and the bulk
The polarization contraction is the complex bilinear SO(6) invariant,
without conjugation. Normal ordering removes self-contractions (a null
polarization also kills them). This result concerns Gaussian composites. -/
noncomputable section
namespace AdS5CFT4.Protected.StressWick
open AdS5CFT4.Protected.Witten.Contact.Four
abbrev Y := Fin 6→ℂ
def pol (a b:Y) := ∑ i:Fin 6,a i*b i
def prop (x y:E4) (a b:Y):ℂ := pol a b/(dist x y:ℂ)^2
def position (x y w v:E4) (a b c e:Y) : ℕ→ℂ
 | 1=>prop x y a b
 | 2=>prop x w a c
 | 3=>prop x v a e
 | 6=>prop y w b c
 | 7=>prop y v b e
 | 11=>prop w v c e
 | _=>0

def sigma (a b c e:Y) := pol a c*pol b e/(pol a b*pol c e)
def tau (a b c e:Y) := pol a e*pol b c/(pol a b*pol c e)

private lemma ratios {ab ac ad bc bd cd:ℂ} (cab:ab≠0) (cac:ac≠0) (cad:ad≠0)
    (cbc:bc≠0) (cbd:bd≠0) (ccd:cd≠0) (p q r s t u:ℂ) (hp:p≠0) (hu:u≠0) :
    ((q/ac^2)*(t/bd^2))/((p/ab^2)*(u/cd^2))=(ab*cd/(ac*bd))^2*(q*t/(p*u)) ∧
    ((r/ad^2)*(s/bc^2))/((p/ab^2)*(u/cd^2))=
      (ab*cd/(ac*bd))^2/(ad*bc/(ac*bd))^2*(r*s/(p*u)) := by
  constructor <;> field_simp [cab,cac,cad,cbc,cbd,ccd,hp,hu] <;> ring

theorem physical_free {n:ℕ} (hn:0<n) {x y w v:E4} (h:separated x y w v)
    (a b c e:Y) (hp:pol a b*pol c e≠0) :
    let g:=position x y w v a b c e
    rawFour n g/(rawTwo n (g 1)*rawTwo n (g 11))=
      free ((4:ℂ)/n) ((U x y w v:ℂ)*sigma a b c e) ((U x y w v:ℂ)/(V x y w v:ℂ)*tau a b c e) := by
  let g:=position x y w v a b c e
  have dab : (dist x y:ℂ)≠0:=by exact_mod_cast (dist_pos.mpr h.1).ne'
  have dac : (dist x w:ℂ)≠0:=by exact_mod_cast (dist_pos.mpr h.2.1).ne'
  have dae : (dist x v:ℂ)≠0:=by exact_mod_cast (dist_pos.mpr h.2.2.1).ne'
  have dbc : (dist y w:ℂ)≠0:=by exact_mod_cast (dist_pos.mpr h.2.2.2.1).ne'
  have dbe : (dist y v:ℂ)≠0:=by exact_mod_cast (dist_pos.mpr h.2.2.2.2.1).ne'
  have dce : (dist w v:ℂ)≠0:=by exact_mod_cast (dist_pos.mpr h.2.2.2.2.2).ne'
  have p1:=left_ne_zero_of_mul hp;have p2:=right_ne_zero_of_mul hp
  have gg:g 1*g 11≠0:=mul_ne_zero (div_ne_zero p1 (pow_ne_zero 2 dab)) (div_ne_zero p2 (pow_ne_zero 2 dce))
  change rawFour n g/(rawTwo n (g 1)*rawTwo n (g 11))=_
  rw [measured_free hn _ gg]
  have r:=ratios dab dac dae dbc dbe dce (pol a b) (pol a c) (pol a e) (pol b c) (pol b e) (pol c e) p1 p2
  have hU:(U x y w v:ℂ)=((dist x y:ℂ)*dist w v/((dist x w:ℂ)*dist y v))^2:=by
    unfold U;push_cast;rfl
  have hV:(V x y w v:ℂ)=((dist x v:ℂ)*dist y w/((dist x w:ℂ)*dist y v))^2:=by
    unfold V;push_cast;rfl
  rw [hU,hV];exact congrArg₂ (free ((4:ℂ)/n)) r.1 r.2

end AdS5CFT4.Protected.StressWick
#print axioms AdS5CFT4.Protected.StressWick.physical_free
