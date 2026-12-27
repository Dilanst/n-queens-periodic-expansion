import ReinasC2Respuesta.CrucesTres
import ReinasC2Respuesta.Cruces

/-! Ampliación del radio de concordancia por una malla auxiliar de igual color. -/
namespace ReinasC2Catalogo.Linea
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto hiding corte
open ReinasEnergia ReinasOperador ReinasGanancia
open ReinasRecorte hiding masa
open ReinasTasas
open ReinasPuente hiding suave defecto
open ReinasInserta hiding pares
open ReinasEstabilidad ReinasMascara ReinasTramo
open ReinasExtraccion hiding Linea
open ReinasCorrespondencia ReinasUnica ReinasComponentes
open ReinasDiscos hiding interiorT
open ReinasMetas ReinasMetas.Malla ReinasDoble.Inversa ReinasPaso ReinasAnaliticas
open ReinasTaylor hiding Cortes exterior
open ReinasExistencia hiding masa
open ReinasRefina ReinasRefina.Centros ReinasDoble.Reduccion ReinasDoble.Cubo
open ReinasTriple.Malla
open ReinasC2Radios.Bandas
open ReinasC2Comparacion (fijo)
open ReinasC2Campo.Malla (caraP dominio cercaId)
open ReinasC2Conjunto.Malla (Tasa Refina unaLinea)
open ReinasC2Respuesta.Lineas
open scoped Classical Matrix
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 3200

variable {n m r : ℕ} {P : Perfil} {N : NucleoL}

theorem redondea (hm : 2 ≤ m) (x : Fin n) (a : ℕ) :
    ∃ i : Fin m, i.val%2 = a%2 ∧ |medio x - medio i| ≤ (3/2:ℝ)/m := by
  have mp : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
  have hn := Nat.zero_lt_of_lt x.isLt
  have hx : (x.val:ℝ)+1 ≤ n := by exact_mod_cast (show x.val+1 ≤ n from x.isLt)
  have h₀ : 0 ≤ medio x * m := by unfold medio; positivity
  have h₁ : medio x * m < m := by
    apply mul_lt_of_lt_one_left mp
    rw [medio,div_lt_one (by positivity : (0:ℝ)<n)]
    linarith only [hx]
  let k := ⌊medio x * m⌋₊
  have hk : k<m := (Nat.floor_lt h₀).mpr h₁
  obtain ⟨j,hj,hp,hl,hu⟩ : ∃ j : ℕ, j<m ∧ j%2=a%2 ∧ j≤k+1 ∧ k≤j+1 := by
    by_cases e : k%2=a%2
    · exact ⟨k,hk,e,by omega,by omega⟩
    by_cases l : k=0
    · exact ⟨1,hm,by omega,by omega,by omega⟩
    exact ⟨k-1,by omega,by omega,by omega,by omega⟩
  refine ⟨⟨j,hj⟩,hp,?_⟩
  have hL : (j:ℝ) ≤ k+1 := by exact_mod_cast hl
  have hU : (k:ℝ) ≤ j+1 := by exact_mod_cast hu
  have hD : (k:ℝ) ≤ medio x * m := Nat.floor_le h₀
  have hE : medio x * m < (k:ℝ)+1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ mp,← abs_of_pos mp,← abs_mul,sub_mul]
  change |medio x*m - (((j:ℝ)+1/2)/m)*m| ≤ 3/2
  rw [div_mul_cancel₀ _ mp.ne',abs_le]
  change -(3/2:ℝ) ≤ medio x*m-((j:ℝ)+1/2) ∧ medio x*m-((j:ℝ)+1/2) ≤ 3/2
  constructor <;> linarith only [hL,hU,hD,hE]

theorem intermedia (hm : 2 ≤ m) (hmn : 5*m ≤ n) (p : PuntoV n)
    {s : ℕ} (q : PuntoV s) (hc : clase p = clase q)
    (hd : |medio q.1-medio p.1| ≤ 7/(n:ℝ) ∧ |medio q.2-medio p.2| ≤ 7/(n:ℝ)) :
    ∃ z : PuntoV m, cerca z p ∧ cerca z q := by
  obtain ⟨x,hx,dx⟩ := redondea hm p.1 p.1.val
  obtain ⟨y,hy,dy⟩ := redondea hm p.2 p.2.val
  have he : clase (x,y) = clase p := by simp only [clase]; omega
  have mp : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hmn' : (5:ℝ)*m ≤ n := by exact_mod_cast hmn
  have h : 7/(n:ℝ) + (3/2:ℝ)/m ≤ 3/m := by
    rw [← le_sub_iff_add_le,← sub_div,div_le_div_iff₀ np mp]
    linarith only [hmn',mp]
  have h' : (3/2:ℝ)/m ≤ 3/m := div_le_div_of_nonneg_right (by norm_num) mp.le
  exact ⟨(x,y),⟨he,dx.trans h',dy.trans h'⟩,he.trans hc,
    (abs_sub_le _ (medio p.1) _).trans ((add_le_add hd.1 dx).trans h),
    (abs_sub_le _ (medio p.2) _).trans ((add_le_add hd.2 dy).trans h)⟩

theorem radioSiete {u : Valor} (hu : Concorde u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ m ≥ n, ∀ (p : PuntoV n) (q : PuntoV m),
      clase p = clase q →
      (|medio q.1-medio p.1| ≤ 7/(n:ℝ) ∧ |medio q.2-medio p.2| ≤ 7/(n:ℝ)) →
      |u n p-u m q| ≤ C/n := by
  obtain ⟨A,ha,hA⟩ := hu
  obtain ⟨K,hK⟩ := eventually_atTop.1 hA
  refine ⟨12*A,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (5*K),eventually_ge_atTop 25] with n h hn m hm p q hc hd
  let l := n/5
  have hl : 2 ≤ l := by unfold l; omega
  have hp : (0:ℝ)<l := by exact_mod_cast (show 0<l by omega)
  have hnp : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hln : l ≤ n := by unfold l; omega
  have hnl : (n:ℝ) ≤ 6*l := by exact_mod_cast (show n ≤ 6*l by unfold l; omega)
  obtain ⟨z,hz,hw⟩ := intermedia hl (by unfold l; omega) p q hc hd
  have hz' := hK l (by unfold l; omega)
  have h₁ : |u l z-u n p| ≤ A/l := by
    rw [le_div_iff₀ hp,mul_comm]
    exact (hz' ⟨_,hln,z,p,hz⟩).2.2
  have h₂ : |u l z-u m q| ≤ A/l := by
    rw [le_div_iff₀ hp,mul_comm]
    exact (hz' ⟨_,hln.trans hm,z,q,hw⟩).2.2
  rw [abs_sub_comm] at h₁
  refine (abs_sub_le _ (u l z) _).trans ((add_le_add h₁ h₂).trans ?_)
  rw [← add_div,div_le_div_iff₀ hp hnp]
  linarith only [mul_le_mul_of_nonneg_left hnl ha]

theorem soloUno {α : Type} (s : Finset α) (R : α → Prop) (f : α → ℝ)
    (a : α) (ha : a ∈ s) (h : R a) (h' : ∀ b, R b → b=a) :
    (∑ b ∈ s, if R b then f b else 0) = f a := by
  rw [sum_eq_single_of_mem a ha,if_pos h]
  exact fun b _ hb => if_neg (fun hR => hb (h' b hR))

theorem precioPuntas {α : Type} (s u : Finset α) (f e : α → ℝ) {B : ℝ}
    (hb : 0 ≤ B) (he : ∀ x ∈ s, 0 ≤ e x)
    (h : ∀ x ∈ s, |f x| ≤ e x ∨ (x ∈ u ∧ |f x| ≤ B)) :
    |∑ x ∈ s, f x| ≤ (∑ x ∈ s, e x) + u.card*B := by
  have h' (x : α) (hx : x ∈ s) : |f x| ≤ e x + (if x ∈ u then B else 0) := by
    rcases h x hx with a|⟨b,c⟩
    · exact a.trans (le_add_of_nonneg_right (by split <;> positivity))
    rw [if_pos b]
    exact c.trans (le_add_of_nonneg_left (he x hx))
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h').trans ?_)
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul]
  have hsu : s.filter (fun x => x ∈ u) ⊆ u := fun _ h => (mem_filter.mp h).2
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hsu) hb)

theorem pareo {α β : Type} (s u : Finset α) (t v : Finset β) (R : α → β → Prop)
    (f : α → ℝ) (g : β → ℝ) (e : α → ℝ) {B : ℝ}
    (hb : 0 ≤ B) (hf : ∀ x ∈ s, |f x| ≤ B) (hg : ∀ y ∈ t, |g y| ≤ B)
    (he : ∀ x ∈ s, 0 ≤ e x)
    (hR : ∀ x y, R x y → x ∈ s ∧ y ∈ t ∧ |f x - g y| ≤ e x)
    (hfR : ∀ x y z, R x y → R x z → y=z) (hgR : ∀ x z y, R x y → R z y → x=z)
    (hu : ∀ x ∈ s, x ∉ u → ∃ y, R x y) (hv : ∀ y ∈ t, y ∉ v → ∃ x, R x y) :
    |(∑ x ∈ s, f x) - ∑ y ∈ t, g y| ≤ (∑ x ∈ s, e x) + u.card*B + v.card*B := by
  let w := fun x y => if R x y then g y else 0
  refine (abs_sub_le _ (∑ x ∈ s, ∑ y ∈ t, w x y) _).trans (add_le_add ?_ ?_)
  · rw [← sum_sub_distrib]
    apply precioPuntas s u _ _ hb he
    intro x hx
    by_cases h : ∃ y, R x y
    · obtain ⟨y,hy⟩ := h
      left
      obtain ⟨_,hyt,hy'⟩ := hR x y hy
      unfold w
      rw [soloUno t (R x) g y hyt hy (fun z hz => hfR x z y hz hy)]
      exact hy'
    right
    refine ⟨Classical.byContradiction fun hn => h (hu x hx hn),?_⟩
    have ha : (∑ y ∈ t, w x y) = 0 := sum_eq_zero (fun y _ => if_neg fun hxy => h ⟨y,hxy⟩)
    rw [ha,sub_zero]
    exact hf x hx
  · rw [sum_comm,← sum_sub_distrib]
    have hzero : (∑ _ ∈ t, (0:ℝ)) + v.card*B = v.card*B := by simp
    refine le_trans ?_ hzero.le
    apply precioPuntas t v _ _ hb (by simp)
    intro y hy
    by_cases h : ∃ x, R x y
    · obtain ⟨x,hx⟩ := h
      left
      have ha : (∑ z ∈ s, w z y) = g y :=
        soloUno s (fun z => R z y) (fun _ => g y) x (hR x y hx).1 hx (fun z hz => hgR z x y hz hx)
      rw [ha,sub_self,abs_zero]
    right
    refine ⟨Classical.byContradiction fun hn => h (hv y hy hn),?_⟩
    have ha : (∑ x ∈ s, w x y) = 0 := sum_eq_zero (fun x _ => if_neg fun hxy => h ⟨x,hxy⟩)
    rw [ha,zero_sub,abs_neg]
    exact hg y hy

/-! Transporte de cada componente de la suma interior de XKK. -/

def pareja (p : PuntoV n) (p' : PuntoV (r*n)) (i k : Fin 4) (q : PuntoV n) (u : Fin r) : ℝ :=
  if h : ∃ z, une p p' i (q,u) z then (caraP h.choose k).2 else (caraP q k).2

theorem parejaValor {p : PuntoV n} {p' : PuntoV (r*n)} {i : Fin 4}
    {q : PuntoV n} {u : Fin r} {z : PuntoV (r*n)}
    (h : une p p' i (q,u) z) (k : Fin 4) : pareja p p' i k q u = (caraP z k).2 := by
  have hh : ∃ w, une p p' i (q,u) w := ⟨z,h⟩
  rw [pareja,dif_pos hh,ReinasC2Respuesta.Lineas.funcion hh.choose_spec h]

set_option maxHeartbeats 2500000 in
theorem parejaDatos {p : PuntoV n} {p' : PuntoV (r*n)} (a : cerca p p')
    (i k : Fin 4) (q : PuntoV n) (u : Fin r) :
    Dom (caraP q k).1 (pareja p p' i k q u) ∧
    |pareja p p' i k q u - (caraP q k).2| ≤ ((14:ℕ):ℝ)/n := by
  by_cases hh : ∃ z, une p p' i (q,u) z
  · obtain ⟨z,h⟩ := hh
    rw [parejaValor h]
    have ht : (caraP q k).1 = (caraP z k).1 := (colores a h).2 k
    rw [ht]
    exact ⟨dominio z k,distanciaCara k (colores a h).1 (ReinasC2Respuesta.Lineas.distancia a h)⟩
  rw [pareja,dif_neg hh,sub_self,abs_zero]
  exact ⟨dominio q k,by positivity⟩

def salto (N : NucleoL) (p : PuntoV n) (p' : PuntoV (r*n)) (i j k : Fin 4)
    (q : PuntoV n) (u : Fin r) : ℝ :=
  |N.J (caraP p' j) ((caraP q k).1,pareja p p' i k q u) - N.J (caraP p j) (caraP q k)|

theorem saltoTotal (hN : nucleoFisicoJ P N) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {n r : ℕ} {p : PuntoV n} {p' : PuntoV (r*n)}, cerca p p' →
      ∀ (i j k : Fin 4), i ≠ k → ∀ u : Fin r,
      (∑ q ∈ rectaDe p i, salto N p p' i j k q u) ≤ D := by
  obtain ⟨D,hd,hD⟩ := precioSeccion hN 14
  refine ⟨D,hd,?_⟩
  intro n r p p' a i j k hik u
  have hn := Nat.zero_lt_of_lt p.1.isLt
  have ht : (caraP p j).1 = (caraP p' j).1 :=
    hojasCarasCentro (parCentroSuma (p:=p) (q:=p') a.1) j
  have ha : Dom (caraP p j).1 (caraP p' j).2 := by rw [ht]; exact dominio p' j
  have hb : |(caraP p' j).2 - (caraP p j).2| ≤ ((14:ℕ):ℝ)/n := by
    apply distanciaCara j a.1
    have hh : 3/(n:ℝ) ≤ 7/n := div_le_div_of_nonneg_right (by norm_num) (by positivity)
    exact ⟨a.2.1.trans hh,a.2.2.trans hh⟩
  have h := hD p hik (caraP p j).1 _ _ (dominio p j) ha hb (fun q => pareja p p' i k q u)
    (fun q _ => (parejaDatos a i k q u).1) (fun q _ => (parejaDatos a i k q u).2)
  have hf : ((caraP p j).1,(caraP p' j).2) = caraP p' j := Prod.ext ht rfl
  rw [div_le_div_iff_of_pos_right (by positivity : (0:ℝ)<n),hf] at h
  exact h

def termino (N : NucleoL) (p : PuntoV n) (j k : Fin 4) (q : PuntoV n) :=
  N.J (caraP p j) (caraP q k)*amplitud n q

def pieza (N : NucleoL) (i j k : Fin 4) (n : ℕ) (p : PuntoV n) :=
  (∑ q ∈ rectaDe p i, termino N p j k q)/(n:ℝ)

theorem cotas (hN : nucleoFisicoJ P N) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n : ℕ in atTop, ∀ (p q : PuntoV n) (j k : Fin 4),
      |N.J (caraP p j) (caraP q k)| ≤ M ∧ |amplitud n q| ≤ M ∧ |termino N p j k q| ≤ M*M := by
  obtain ⟨B,_,hb,_,hB,_⟩ := moduloJ hN
  obtain ⟨A,ha,hA⟩ := ReinasRefina.Centros.acotada masaConcorde
  refine ⟨B+A,by positivity,?_⟩
  filter_upwards [hA] with n h p q j k
  have a : |N.J (caraP p j) (caraP q k)| ≤ B+A :=
    (hB _ _ _ _ (dominio p j) (dominio q k)).trans (le_add_of_nonneg_right ha)
  have b : |amplitud n q| ≤ B+A := (h q).trans (le_add_of_nonneg_left hb)
  exact ⟨a,b,productoAbsoluto a b⟩

theorem transporta {p : PuntoV n} {p' : PuntoV (r*n)} (a : cerca p p') (hr : 0<r)
    (i : Fin 4) (f : PuntoV n → ℝ) (g : PuntoV (r*n) → ℝ)
    (e : PuntoV n → Fin r → ℝ) {B D : ℝ}
    (hb : 0 ≤ B) (hf : ∀ x, |f x| ≤ B) (hg : ∀ y, |g y| ≤ B)
    (he : ∀ x u, 0 ≤ e x u) (hD : ∀ u, (∑ x ∈ rectaDe p i, e x u) ≤ D)
    (hR : ∀ x u y, une p p' i (x,u) y → |f x - g y| ≤ e x u) :
    |(∑ x ∈ rectaDe p i, f x)/(n:ℝ) - (∑ y ∈ rectaDe p' i, g y)/((r*n:ℕ):ℝ)| ≤
      (D+120*B)/n := by
  let S := rectaDe p i ×ˢ (univ : Finset (Fin r))
  let U := puntas p i 7 ×ˢ (univ : Finset (Fin r))
  let V := puntas p' i (7*r)
  have hu (x : PuntoV n × Fin r) (hx : x ∈ S) (h : x ∉ U) : ∃ y, une p p' i x y :=
    (ReinasC2Respuesta.Lineas.ida a (mem_product.mp hx).1 (fun t => h (mem_product.mpr ⟨t,mem_univ _⟩)) x.2).exists
  have H := pareo S U (rectaDe p' i) V (une p p' i) (fun x => f x.1) g
    (fun x => e x.1 x.2) hb (fun _ _ => hf _) (fun _ _ => hg _) (fun _ _ => he _ _)
    (fun x y h => ⟨mem_product.mpr ⟨h.1,mem_univ _⟩,(dato h.2).1,hR x.1 x.2 y h⟩)
    (fun _ _ _ => ReinasC2Respuesta.Lineas.funcion) (fun _ _ _ => ReinasC2Respuesta.Lineas.inyecta) hu (fun _ hy h => (ReinasC2Respuesta.Lineas.regreso a hy h).exists)
  have hE : (∑ x ∈ S, e x.1 x.2) ≤ (r:ℝ)*D := by
    unfold S
    rw [sum_product,sum_comm]
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      (sum_le_sum (s:=(univ : Finset (Fin r))) (fun u _ => hD u))
  have hU : (U.card:ℝ) ≤ 60*r := by
    unfold U
    rw [card_product,card_univ,Fintype.card_fin]
    exact_mod_cast Nat.mul_le_mul_right r (show (puntas p i 7).card ≤ 60 from cuentaPuntas p i 7)
  have hV : (V.card:ℝ) ≤ 60*r := by
    have hc := cuentaPuntas p' i (7*r)
    exact_mod_cast (show V.card ≤ 60*r by unfold V; omega)
  have hF : (∑ x ∈ S, f x.1) = (r:ℝ)*(∑ q ∈ rectaDe p i, f q) := by
    unfold S
    rw [sum_product]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_sum]
  rw [hF] at H
  have hn := Nat.zero_lt_of_lt p.1.isLt
  have hp : (0:ℝ)<r*n := by positivity
  have hmul (x : ℝ) : x/n = (r:ℝ)*x/(r*n) := by field_simp; ring
  rw [Nat.cast_mul,hmul (∑ q ∈ rectaDe p i, f q),← sub_div,abs_div,abs_of_pos hp,
    hmul (D+120*B),div_le_div_iff_of_pos_right hp]
  exact H.trans ((add_le_add (add_le_add hE (mul_le_mul_of_nonneg_right hU hb))
    (mul_le_mul_of_nonneg_right hV hb)).trans_eq (by ring))

set_option maxHeartbeats 2500000 in
theorem comparaPieza (hN : nucleoFisicoJ P N) (i j k : Fin 4) (hik : i ≠ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 0<r →
      ∀ (p : PuntoV n) (p' : PuntoV (r*n)), cerca p p' →
      |pieza N i j k n p-pieza N i j k (r*n) p'| ≤ C/n := by
  obtain ⟨M,hm,hM⟩ := cotas hN
  obtain ⟨K,hK⟩ := eventually_atTop.1 hM
  obtain ⟨D,hd,hD⟩ := saltoTotal hN
  obtain ⟨C,hc,hC⟩ := radioSiete masaConcorde
  refine ⟨(D*M+M*C)+120*(M*M),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop K,hC,eventually_gt_atTop 0] with n h t hn r hr p p' a
  have hn' := Nat.le_mul_of_pos_left n hr
  have h₁ := hK n h
  have h₂ := hK _ (h.trans hn')
  apply transporta (D:=D*M+M*C) a hr i (termino N p j k) (termino N p' j k)
    (fun q u => salto N p p' i j k q u*M + M*(C/n))
    (mul_nonneg hm hm) (fun q => (h₁ p q j k).2.2) (fun z => (h₂ p' z j k).2.2)
  · intro q u
    unfold salto
    positivity
  · intro u
    rw [sum_add_distrib,← sum_mul,sum_const,nsmul_eq_mul]
    refine add_le_add (mul_le_mul_of_nonneg_right (hD a i j k hik u) hm) ?_
    have hs : ((rectaDe p i).card:ℝ) ≤ n := by exact_mod_cast ReinasC2Respuesta.Lineas.cupo p i
    exact (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ M*(C/n))).trans_eq (by field_simp)
  intro q u z hq
  have hq' := t _ hn' q z (colores a hq).1 (ReinasC2Respuesta.Lineas.distancia a hq)
  have he : (caraP q k).1 = (caraP z k).1 := (colores a hq).2 k
  unfold salto termino
  rw [parejaValor hq,he]
  have he' : ((caraP z k).1,(caraP z k).2) = caraP z k := rfl
  rw [he',abs_sub_comm (N.J (caraP p' j) (caraP z k))]
  rw [show N.J (caraP p j) (caraP q k)*amplitud n q -
      N.J (caraP p' j) (caraP z k)*amplitud (r*n) z =
        (N.J (caraP p j) (caraP q k)-N.J (caraP p' j) (caraP z k))*amplitud n q +
        N.J (caraP p' j) (caraP z k)*(amplitud n q-amplitud (r*n) z) by ring]
  exact (abs_add_le _ _).trans (add_le_add (productoAbsoluto le_rfl (h₁ p q j k).2.1)
    (productoAbsoluto (h₂ p' z j k).1 hq'))

open ReinasC2Respuesta.Cruces (Dos sinGasto)
open ReinasC2Comparacion.Variacion (defecto)

theorem dosPieza (hN : nucleoFisicoJ P N) (i j k : Fin 4) (hik : i ≠ k) :
    Dos (fun n _ p _ => pieza N i j k n p) := by
  obtain ⟨M,hm,hM⟩ := cotas hN
  obtain ⟨K,hK⟩ := eventually_atTop.1 hM
  obtain ⟨C,hc,hC⟩ := comparaPieza hN i j k hik
  have bh {m : ℕ} (h : K ≤ m) (p : PuntoV m) : |pieza N i j k m p| ≤ M*M+C := by
    have hp := Nat.zero_lt_of_lt p.1.isLt
    have hm' : (0:ℝ)<m := by positivity
    rw [pieza,abs_div,abs_of_pos hm']
    refine le_trans ?_ (le_add_of_nonneg_right hc)
    rw [div_le_iff₀ hm',mul_comm (M*M)]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hb := sum_le_sum (s:=rectaDe p i) (fun q _ => (hK m h p q j k).2.2)
    rw [sum_const,nsmul_eq_mul] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast ReinasC2Respuesta.Lineas.cupo p i) (mul_nonneg hm hm))
  constructor
  · refine ⟨M*M+C,by positivity,?_⟩
    filter_upwards [eventually_ge_atTop K,hC] with n h t r hr m hm' q
    apply sinGasto (A:=M*M+C) (by positivity) (bh h) (bh (h.trans (Nat.le_mul_of_pos_left n hr)))
    exact fun p p' a => (t r hr p p' a).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity))
  refine ⟨M*M+C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop K] with n h r hr m hm' q
  refine sinGasto (A:=M*M+C) (by positivity) (fun _ => bh (h.trans hm') q) (fun _ => bh (h.trans hm') q) ?_
  intro x y _
  change |pieza N i j k m q - pieza N i j k m q| ≤ (M*M+C)/n
  rw [sub_self,abs_zero]
  positivity

theorem dosSeccion (hN : nucleoFisicoJ P N) (i j : Fin 4) :
    Dos (fun _ _ p _ => seccionLinea N p i j) := by
  have he {n : ℕ} (p : PuntoV n) : seccionLinea N p i j =
      ∑ k, if k=i then 0 else pieza N i j k n p := by
    unfold seccionLinea
    rw [sum_comm,sum_div]
    refine sum_congr rfl fun k _ => ?_
    by_cases e : k=i
    · simp [e]
    simp only [if_neg e,pieza,termino]
  simp only [he]
  apply ReinasC2Respuesta.Cruces.suma univ (fun k n _ p _ => if k=i then 0 else pieza N i j k n p)
  intro k
  by_cases e : k=i
  · simp only [if_pos e]
    exact ReinasC2Respuesta.Cruces.cero
  simp only [if_neg e]
  exact dosPieza hN i j k (Ne.symm e)

theorem dosLinea (hN : nucleoFisicoJ P N) :
    Dos (fun n _ p _ => unaLinea N n p) := by
  simp only [ReinasC2Respuesta.Lineas.lectura]
  apply ReinasC2Respuesta.Cruces.suma univ (fun i n _ p _ =>
    ∑ j, if i=j then 0 else seccionLinea N p i j * amplitud n p)
  intro i
  apply ReinasC2Respuesta.Cruces.suma univ (fun j n _ p _ =>
    if i=j then 0 else seccionLinea N p i j * amplitud n p)
  intro j
  by_cases e : i=j
  · simp only [if_pos e]
    exact ReinasC2Respuesta.Cruces.cero
  simp only [if_neg e]
  exact (dosSeccion hN i j).por (ReinasC2Respuesta.Cruces.levanta masaConcorde)

def traza (n : ℕ) := promedioPlano (unaLinea fijo n)

theorem limiteXKK :
    ∃ a D : ℝ, Tendsto traza atTop (𝓝 a) ∧ ∀ᶠ n : ℕ in atTop, |traza n-a| ≤ D/n := by
  have hN : nucleoFisicoJ ReinasTriple.Malla.fisicas.choose fijo :=
    ReinasTriple.Malla.fisicas.choose_spec.choose_spec.1
  obtain ⟨a,D,ha,hD⟩ := (dosLinea hN).limite
  have he (n : ℕ) (hn : 0<n) :
      ReinasC2Respuesta.Cruces.media (fun n _ p _ => unaLinea fijo n p) n n = traza n := by
    have hc (x : ℝ) : promedioPlano (fun _ : PuntoV n => x) = x := by
      rw [promedioPlano,sum_const,card_univ,nsmul_eq_mul]
      simp only [PuntoV,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
      rw [div_eq_iff (by positivity)]
      ring
    exact hc (traza n)
  refine ⟨a,D,ha.congr' ?_,?_⟩
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact he n hn
  filter_upwards [hD,eventually_gt_atTop 0] with n h hn
  rw [← he n hn]
  exact h

theorem identifica (r : ℝ) :
    Tendsto ReinasC2Respuesta.Cruces.saldo atTop (𝓝 (r-limiteXKK.choose/2)) ↔
      Tendsto defecto atTop (𝓝 r) := by
  have ht := limiteXKK.choose_spec.choose_spec.1.div_const 2
  constructor
  · intro h
    have hh := h.add ht
    rw [sub_add_cancel] at hh
    apply hh.congr'
    filter_upwards with n
    rw [ReinasC2Respuesta.Cruces.saldo,traza,sub_add_cancel]
  intro h
  exact h.sub ht

theorem refina : Refina ReinasC2Respuesta.Cruces.saldo ↔ Refina defecto := by
  rw [ReinasC2Conjunto.Malla.refinaIff,ReinasC2Conjunto.Malla.refinaIff]
  constructor
  · rintro ⟨s,hs⟩
    refine ⟨s+limiteXKK.choose/2,(identifica _).mp ?_⟩
    rw [add_sub_cancel_right]
    exact hs
  rintro ⟨r,hr⟩
  exact ⟨_,(identifica r).mpr hr⟩

theorem objetivo (hf : FilaCuarta 3) (hl : LlegaTres 2) :
    ObjetivoFinal ↔ Refina defecto :=
  (ReinasC2Respuesta.Cruces.objetivo hf hl).trans refina

def segundo (r : ℝ) := ReinasC2Respuesta.Cruces.segundo (r-limiteXKK.choose/2)

theorem valor (hf : FilaCuarta 3) (hl : LlegaTres 2) (r : ℝ) :
    ConcluyeDos predictorFis (ReinasRefina.Cierre.principal+corrUno) (segundo r) ↔
      Tendsto defecto atTop (𝓝 r) :=
  (ReinasC2Respuesta.Cruces.valor hf hl (r-limiteXKK.choose/2)).trans (identifica r)

theorem tasaSaldo :
    Tasa (fun n => ReinasFibras.Malla.conjunto n - defecto n)
      (ReinasC2Conjunto.Malla.correccion-ReinasC2Conjunto.Malla.limiteLisa.choose/4-
        ReinasC2Respuesta.Cruces.limiteCruces.choose/4-limiteXKK.choose/2) := by
  have h : Tasa (fun n => traza n/2) (limiteXKK.choose/2) := by
    refine ⟨limiteXKK.choose_spec.choose/2,?_⟩
    filter_upwards [limiteXKK.choose_spec.choose_spec.2] with n hn
    rw [← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (div_le_div_of_nonneg_right hn (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)
  obtain ⟨C,hC⟩ := ReinasC2Respuesta.Cruces.tasaSaldo.resta h
  refine ⟨C,?_⟩
  filter_upwards [hC] with n hn
  have he : ReinasFibras.Malla.conjunto n - defecto n =
      (ReinasFibras.Malla.conjunto n - ReinasC2Respuesta.Cruces.saldo n) - traza n/2 := by
    rw [ReinasC2Respuesta.Cruces.saldo,traza]
    ring
  rw [he]
  exact hn

end
end ReinasC2Catalogo.Linea

