import AdS5CFT4.Perturbative.SL2FullRTTTwoExchange

/-! Selected actual two-root on-shell transfer action on a polynomial
state; the unwanted terms cancel by physical Bethe equations. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2.FullRTT
open Matrix Complex
def vacA(L:ℕ)(u:ℂ):ℂ:=(u+I/2)^L
def vacD(L:ℕ)(u:ℂ):ℂ:=(u-I/2)^L
def stateTwo {n:ℕ}(s:List (Fin n))(v w:ℂ):P n:=
    Crow s v (Crow s w 1)

theorem two_row_action {n:ℕ}(s:List (Fin n))(T:ℂ→Op n)(e:ℂ→ℂ)(η:ℂ)
    (u v w:ℝ)(uv:u≠v)(uw:u≠w)(vw:v≠w)
    (H:∀x y,x≠y→T x*Crow s y=fw η x y • (Crow s y*T x)+gw η x y • (Crow s x*T y))
    (V:∀x,T x 1=e x • (1:P n))(C0:Commute (Crow s (v:ℂ)) (Crow s (u:ℂ))):
    T (u:ℂ) (stateTwo s v w)=
      (fw η u v*fw η u w*e u) • stateTwo s v w+
      (gw η u v*fw η v w*e v) • stateTwo s u w+
      (gw η u w*fw η w v*e w) • stateTwo s u v:=by
  have E:=two_exchange (Crow s) T η (u:ℂ) (v:ℂ) (w:ℂ)
    (by exact_mod_cast uv) (by exact_mod_cast uw) (by exact_mod_cast vw) H C0
  have F:=congrArg (fun z:Op n=>z (1:P n)) E
  simp only [Module.End.mul_apply,LinearMap.add_apply,LinearMap.smul_apply,V,map_smul,smul_smul,
    stateTwo] at F ⊢
  exact F

private theorem cancel_coeffs {B:Type*}[AddCommGroup B][Module ℂ B]
    (p q a b c d e f:ℂ)(x y z:B)(h:b=e)(k:d=f):
    (p • x+(a*b) • y+(c*d) • z)+(q • x+(-a*e) • y+(-c*f) • z)=(p+q) • x:=by
  rw [h,k,add_smul,neg_mul,neg_mul,neg_smul,neg_smul]
  abel

theorem actual_two_on_shell {n:ℕ}(s:List (Fin n))(hs:s.Nodup)
    (u v w:ℝ)(uv:u≠v)(uw:u≠w)(vw:v≠w)
    (V:fw I v w*vacA s.length v=fw (-I) v w*vacD s.length v)
    (W:fw I w v*vacA s.length w=fw (-I) w v*vacD s.length w):
    (Arow s u+Drow s u) (stateTwo s v w)=
      (fw I u v*fw I u w*vacA s.length u+fw (-I) u v*fw (-I) u w*vacD s.length u) •
        stateTwo s v w:=by
  have A:=two_row_action s (Arow s) (vacA s.length) I u v w uv uw vw
    (actual_A_C_fw s hs) (fun x=>(actual_vacuum_eigenvalues s hs x).1)
    (actual_C_real_exchange s hs v u)
  have D:=two_row_action s (Drow s) (vacD s.length) (-I) u v w uv uw vw
    (actual_D_C_offshell s hs) (fun x=>(actual_vacuum_eigenvalues s hs x).2.1)
    (actual_C_real_exchange s hs v u)
  rw [LinearMap.add_apply,A,D]
  have H(x y:ℂ):gw (-I) x y= -gw I x y:=by unfold gw;ring
  rw [H,H]
  simp only [mul_assoc] at V W ⊢
  exact cancel_coeffs _ _ _ _ _ _ _ _ _ _ _ V W

#print axioms actual_two_on_shell
end AdS5CFT4.Perturbative.SL2.FullRTT
