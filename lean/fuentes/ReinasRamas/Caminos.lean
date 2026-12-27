import ReinasRamas.Colores
import ReinasFibras.Permutaciones
import ReinasDiscos.Ancla

namespace ReinasRamas.Camino
open Finset ReinasFibras.Hoja ReinasDiscos.Ancla ReinasComponentes.Llegada
open scoped Classical Matrix Matrix.L2OpNorm
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 2500

variable {s r j : ℕ} {C ρ U δ : ℝ} {D : Fin s → Fin s → ℝ}


abbrev Mat (s : ℕ) := Matrix (Fin s) (Fin s) ℝ
def base (D : Fin s → Fin s → ℝ) (δ : ℝ) : Mat s :=
  Matrix.of (fun i j => centrada D (i,j) / δ)
def eleva (A : Mat s) : Matrix (Fin s) (Fin s) ℂ := Matrix.of fun i j => (A i j : ℂ)
def Contrae (A : Mat s) :=
  ∀ v : Fin s → ℝ, ∑ i, (A *ᵥ v) i ^ 2 ≤ ∑ i, v i ^ 2

/-- Cada arista contraída representa un camino dividido por δ elevado
a su longitud. Las dos orientaciones admiten las mismas cotas. -/
structure Regular (A : Mat s) (U : ℝ) : Prop where
  op : Contrae A
  rev : Contrae Aᵀ
  fila : ∀ i, ∑ j, (A i j)^2 ≤ U/s
  col : ∀ j, ∑ i, (A i j)^2 ≤ U/s
  par : ∀ i j, |A i j| ≤ U/s

variable {A B : Mat s}

theorem levanta (A : Mat s) (v : Fin s → ℝ) (i : Fin s) :
    (eleva A *ᵥ fun k => (v k : ℂ)) i = (((A *ᵥ v) i : ℝ) : ℂ) := by
  simp only [Matrix.mulVec,dotProduct,eleva,Matrix.of_apply,Complex.ofReal_sum,Complex.ofReal_mul]

theorem contraccion (A : Mat s) (h : ‖eleva A‖ ≤ 1) : Contrae A := by
  intro v
  let f := fun k => (v k : ℂ)
  let u := (EuclideanSpace.equiv (Fin s) ℂ).symm f
  have he := (Matrix.l2_opNorm_mulVec (eleva A) u).trans
    ((mul_le_mul_of_nonneg_right h (norm_nonneg u)).trans_eq (one_mul _))
  have hp := pow_le_pow_left₀ (norm_nonneg _) he 2
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2] at hp
  change (∑ i, ‖(eleva A *ᵥ f) i‖^2) ≤ ∑ i, ‖f i‖^2 at hp
  simpa only [f,levanta,Complex.norm_real,Real.norm_eq_abs,sq_abs] using hp

theorem matrizBase (hD : Clase D C ρ) (hδ : 0 < δ) (hρ : ρ ≤ δ) :
    ‖eleva (base D δ)‖ ≤ 1 := by
  have he : eleva (base D δ) = ((δ:ℂ)⁻¹) • axial D := by
    apply Matrix.ext
    intro i k
    simp only [eleva,axial,base,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,
      Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_inv,div_eq_mul_inv,mul_comm]
  rw [he,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ]
  exact (inv_mul_le_iff₀ hδ).mpr (by rw [mul_one]; exact hD.operador.trans hρ)

theorem cotaBase (hD : Clase D C ρ) (hδ : 0 < δ) (i k : Fin s) :
    |base D δ i k| ≤ (C/δ)/s := by
  have hs : 0 < (s:ℝ) := by exact_mod_cast hD.tam
  have hc : |centrada D (i,k)| ≤ C/s := by
    obtain ⟨h₀,h₁⟩ := hD.entrada i k
    rw [le_div_iff₀ hs,mul_comm,← abs_of_pos hs,← abs_mul,centrada,mul_sub,mul_inv_cancel₀ hs.ne']
    exact abs_le.mpr ⟨by linarith [hD.uno,mul_nonneg hs.le h₀],by linarith⟩
  rw [base,Matrix.of_apply,abs_div,abs_of_pos hδ,div_right_comm C]
  exact div_le_div_of_nonneg_right hc hδ.le

theorem caminoBase (hD : Clase D C ρ) (hδ : 0 < δ) (hρ : ρ ≤ δ)
    (hu : 1 ≤ U) (hc : (C/δ)^2 ≤ U) : Regular (base D δ) U := by
  have he := matrizBase hD hδ hρ
  have ht : eleva ((base D δ)ᵀ) = (eleva (base D δ))ᴴ := by
    apply Matrix.ext
    intro i k
    simp [eleva]
  have hs : 0 < (s:ℝ) := by exact_mod_cast hD.tam
  have aux (v : Fin s → ℝ) (hv : ∀ i, |v i| ≤ (C/δ)/s) :
      ∑ i, v i^2 ≤ U/s := by
    calc
      _ ≤ ∑ _ : Fin s, ((C/δ)/s)^2 := by
        refine sum_le_sum fun i _ => ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hv i) 2
      _ = (C/δ)^2/s := by
        rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
        field_simp
        ring
      _ ≤ _ := div_le_div_of_nonneg_right hc hs.le
  refine ⟨contraccion _ he,contraccion _ ?_,fun i => aux _ (cotaBase hD hδ i),
    fun j => aux _ (fun i => cotaBase hD hδ i j),?_⟩
  · rw [ht,Matrix.l2_opNorm_conjTranspose]
    exact he
  intro i j
  exact (cotaBase hD hδ i j).trans (div_le_div_of_nonneg_right
    (show C/δ ≤ U by nlinarith [sq_nonneg (C/δ - 1)]) hs.le)

theorem gira (h : Regular A U) : Regular Aᵀ U := by
  refine ⟨h.rev,?_,h.col,h.fila,fun i k => h.par k i⟩
  rw [Matrix.transpose_transpose]
  exact h.op

theorem compone (ha : Contrae A) (hb : Contrae B) : Contrae (A*B) := by
  intro v
  simp only [← Matrix.mulVec_mulVec]
  exact (ha _).trans (hb v)

theorem columna (ha : Contrae A) {j : Fin s} (hb : ∑ i, (B i j)^2 ≤ U/s) :
    ∑ i, ((A*B) i j)^2 ≤ U/s := by
  exact (ha (fun i => B i j)).trans hb

theorem concatena (ha : Regular A U) (hb : Regular B U) : Regular (A*B) U := by
  refine ⟨compone ha.op hb.op,?_,?_,fun j => columna ha.op (hb.col j),?_⟩
  · rw [Matrix.transpose_mul]
    exact compone hb.rev ha.rev
  · intro i
    have h := columna (A:=Bᵀ) (B:=Aᵀ) (j:=i) hb.rev (ha.fila i)
    rw [← Matrix.transpose_mul] at h
    exact h
  · intro i j
    have h := sum_mul_sq_le_sq_mul_sq univ (fun k => A i k) (fun k => B k j)
    have h₀ := (sum_nonneg (s:=univ) (fun k _ => sq_nonneg (A i k))).trans (ha.fila i)
    apply (sq_le_sq₀ (abs_nonneg _) h₀).mp
    rw [sq_abs,Matrix.mul_apply,pow_two (U/_)]
    exact h.trans (mul_le_mul (ha.fila i) (hb.col j) (sum_nonneg fun _ _ => sq_nonneg _) h₀)

/-- Al cerrar el camino se suma una sola vez sobre su índice común. -/
theorem traza (hs : 0 < s) (ha : Regular A U) : |∑ i, A i i| ≤ U := by
  have hp : (0:ℝ) < s := by exact_mod_cast hs
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => ha.par i i)).trans_eq ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ hp.ne']

variable {V : Type} [Fintype V]

/-- Los lazos y las aristas paralelas se conservan. La orientación
sólo determina qué índice recibe la fila de la matriz. -/
structure Arista (V : Type) (s : ℕ) where
  ini : V
  fin : V
  mat : Mat s

abbrev Red (V : Type) (s : ℕ) := Multiset (Arista V s)
variable {G H : Red V s} {v : V}

def marca (v w : V) : ℕ := if v = w then 1 else 0

def valencia (G : Red V s) (w : V) :=
  (G.map (fun e => marca e.ini w + marca e.fin w)).sum

def peso (G : Red V s) (x : V → Fin s) :=
  (G.map (fun e => e.mat (x e.ini) (x e.fin))).prod

def conformes (G : Red V s) (x : V → Fin (r+1)) :=
  ∀ e ∈ G, x e.ini = x e.fin

def activos (G : Red V s) := univ.filter fun w => valencia G w ≠ 0

def paleta (r : ℕ) (G : Red V s) :=
  univ.filter fun x : V → Fin (r+1) => conformes G x ∧ ∀ w, valencia G w ≠ 2 → x w = 0

def suma (G : Red V s) := ∑ x : V → Fin s, peso G x

def validas (G : Red V s) (U : ℝ) := ∀ e ∈ G, Regular e.mat U

def sinHojas (G : Red V s) := ∀ w, valencia G w = 0 ∨ 2 ≤ valencia G w

theorem enPaleta {x : V → Fin (r+1)} :
    x ∈ paleta r G ↔ conformes G x ∧ ∀ w, valencia G w ≠ 2 → x w = 0 := by
  simp only [paleta,mem_filter,mem_univ,true_and]

theorem sumaGrados (G : Red V s) : ∑ w, valencia G w = 2*G.card := by
  induction G using Multiset.induction_on with
  | empty => simp [valencia]
  | cons e G ih =>
    have h (w : V) :
        valencia (e ::ₘ G) w = marca e.ini w + marca e.fin w + valencia G w := by
      simp [valencia]
    simp_rw [h]
    rw [sum_add_distrib,sum_add_distrib,ih,Multiset.card_cons]
    simp [marca]
    omega

omit [Fintype V] in
theorem incidencia (hp : 0 < valencia G v) : ∃ e ∈ G, e.ini = v ∨ e.fin = v := by
  induction G using Multiset.induction_on with
  | empty => simp [valencia] at hp
  | cons e G ih =>
    by_cases h : e.ini = v ∨ e.fin = v
    · exact ⟨e,Multiset.mem_cons_self _ _,h⟩
    have he : valencia (e ::ₘ G) v = valencia G v := by
      simp [valencia,marca,not_or.mp h]
    rw [he] at hp
    obtain ⟨f,hf,hv⟩ := ih hp
    exact ⟨f,Multiset.mem_cons_of_mem hf,hv⟩

omit [Fintype V] in
theorem libre (hz : valencia G v = 0) {α : Type} (x : V → α) (t : α) (e : Arista V s)
    (he : e ∈ G) : Function.update x v t e.ini = x e.ini ∧ Function.update x v t e.fin = x e.fin := by
  obtain ⟨H,rfl⟩ := Multiset.exists_cons_of_mem he
  simp only [valencia,Multiset.map_cons,Multiset.sum_cons,marca] at hz
  have hi : e.ini ≠ v := by intro h; rw [if_pos h] at hz; omega
  have hf : e.fin ≠ v := by intro h; rw [if_pos h] at hz; omega
  exact ⟨Function.update_of_ne hi _ _,Function.update_of_ne hf _ _⟩

omit [Fintype V] in
theorem pesoLibre (hz : valencia G v = 0) (x : V → Fin s) (t : Fin s) :
    peso G (Function.update x v t) = peso G x := by
  unfold peso
  congr 1
  apply Multiset.map_congr rfl
  intro e he
  rw [(libre hz x t e he).1,(libre hz x t e he).2]

omit [Fintype V] in
theorem sigue (hz : valencia G v = 0) {x : V → Fin (r+1)} (hx : conformes G x) (t : Fin (r+1)) :
    conformes G (Function.update x v t) := by
  intro e he
  rw [(libre hz x t e he).1,(libre hz x t e he).2,hx e he]

theorem conserva (hz : valencia G v = 0) {x y : V → Fin (r+1)}
    (hx : x ∈ paleta r G) (hy : y ∈ paleta r G) {a b : Fin (r+1)}
    (he : Function.update x v a = Function.update y v b) : x = y ∧ a = b := by
  constructor
  · funext w
    by_cases h : w = v
    · subst w
      rw [(enPaleta.mp hx).2 v (by omega),(enPaleta.mp hy).2 v (by omega)]
    · simpa only [Function.update_of_ne h] using congrFun he w
  · simpa only [Function.update_self] using congrFun he v

omit [Fintype V] in
/-- Se aísla la incidencia de v con el índice de v a la izquierda. -/
theorem abre (hv : validas G U) (hp : 0 < valencia G v) (r : ℕ) :
    ∃ (u : V) (A : Mat s) (H : Red V s), Regular A U ∧ validas H U ∧
      G.card = H.card+1 ∧
      (∀ w, valencia G w = marca v w + marca u w + valencia H w) ∧
      (∀ x, peso G x = A (x v) (x u) * peso H x) ∧
      ∀ c : V → Fin (r+1), conformes G c ↔ c v = c u ∧ conformes H c := by
  obtain ⟨⟨i,k,A⟩,he,h⟩ := incidencia hp
  have hA : Regular A U := hv _ he
  obtain ⟨H,rfl⟩ := Multiset.exists_cons_of_mem he
  have hH : validas H U := fun e h => hv e (Multiset.mem_cons_of_mem h)
  dsimp only at h
  rcases h with rfl | rfl
  · refine ⟨k,A,H,hA,hH,Multiset.card_cons _ _,?_,?_,?_⟩
    · intro w
      simp [valencia]
    · intro x
      simp [peso]
    · intro c
      simp [conformes]
  · refine ⟨i,Aᵀ,H,gira hA,hH,Multiset.card_cons _ _,?_,?_,?_⟩
    · intro w
      simp [valencia,add_comm (marca i w)]
    · intro x
      simp [peso]
    · intro c
      simp [conformes,eq_comm (a:=c i)]

def permuta (v : V) : (V → Fin s) × Fin s → (V → Fin s) × Fin s :=
  fun p => (Function.update p.1 v p.2,p.1 v)

omit [Fintype V] in
theorem cambiaDos (v : V) : Function.Involutive (permuta (s:=s) v) := by
  rintro ⟨x,i⟩
  simp [permuta]

theorem elimina (v : V) (t : ℝ) (h :
    ∀ x, (∑ i, peso G (Function.update x v i)) = t * peso H x) :
    (s:ℝ)*suma G = t*suma H := by
  let E := (cambiaDos (s:=s) v).toPerm _
  have e := Equiv.sum_comp E (fun p => peso G p.1)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at e
  change (∑ x : V → Fin s, ∑ i, peso G (Function.update x v i)) =
    ∑ x : V → Fin s, ∑ _ : Fin s, peso G x at e
  simp only [h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum] at e
  exact e.symm

/-- El vértice eliminado se vuelve aislado. En el caso de lazo se
recuperan r+1 colores por cada coloración del grafo menor. -/
theorem reduce (hs : 0 < s) (hr : U ≤ (r:ℝ)+1)
    (hg : validas G U) (hv : valencia G v = 2) :
    ∃ (H : Red V s) (t : ℝ), G.card = H.card+1 ∧ validas H U ∧
      valencia H v = 0 ∧ (∀ w, w ≠ v → valencia G w = valencia H w) ∧
      (s:ℝ)*suma G = t*suma H ∧
      |t| * ((paleta r H).card:ℝ) ≤ (paleta r G).card := by
  obtain ⟨u,A,H,hA,hH,hn,hd,hp,hc⟩ := abre hg (show 0 < valencia G v by omega) r
  have h := hd v
  by_cases hu : u = v
  · subst u
    have hz : valencia H v = 0 := by simp [marca,hv] at h; omega
    have hw (w : V) (h : w ≠ v) : valencia G w = valencia H w := by
      simpa [marca,Ne.symm h] using hd w
    refine ⟨H,(∑ i, A i i),hn,hH,hz,hw,elimina v _ ?_,?_⟩
    · intro x
      simp_rw [hp,Function.update_self,pesoLibre hz]
      rw [sum_mul]
    have he : ((paleta r H) ×ˢ univ (α:=Fin (r+1))).card ≤ (paleta r G).card := by
      apply card_le_card_of_injOn (fun p => Function.update p.1 v p.2)
      · rintro ⟨x,i⟩ hx
        obtain ⟨hx,_⟩ := mem_product.mp hx
        obtain ⟨h₁,h₂⟩ := enPaleta.mp hx
        refine enPaleta.mpr ⟨(hc _).mpr ⟨rfl,sigue hz h₁ i⟩,?_⟩
        intro w hne
        have h : w ≠ v := by intro h; exact hne (h.symm ▸ hv)
        rw [Function.update_of_ne h]
        exact h₂ w ((hw w h) ▸ hne)
      · rintro ⟨x,i⟩ hx ⟨y,k⟩ hy he
        obtain ⟨ha,hb⟩ := conserva hz (mem_product.mp hx).1 (mem_product.mp hy).1 he
        exact Prod.ext ha hb
    rw [card_product,card_univ,Fintype.card_fin,mul_comm] at he
    refine (mul_le_mul_of_nonneg_right ((traza hs hA).trans hr) (Nat.cast_nonneg _)).trans ?_
    exact_mod_cast he
  have h₁ : valencia H v = 1 := by simp [marca,hu,hv] at h; omega
  obtain ⟨w,B,K,hB,hK,hk,dk,pk,ck⟩ := abre hH (show 0 < valencia H v by omega) r
  have h₂ := dk v
  have hw : w ≠ v := by intro e; simp [marca,e,h₁] at h₂; omega
  have hz : valencia K v = 0 := by simp [marca,hw,h₁] at h₂; omega
  let L : Red V s := ⟨u,w,Aᵀ*B⟩ ::ₘ K
  have dl (a : V) : valencia L a = marca u a + marca w a + valencia K a := by
    simp [L,valencia]
  have hL : validas L U := by
    intro e he
    rcases Multiset.mem_cons.mp he with rfl|h
    · exact concatena (gira hA) hB
    · exact hK _ h
  have hl : valencia L v = 0 := by rw [dl,hz]; simp [marca,hu,hw]
  have he (a : V) (ha : a ≠ v) : valencia G a = valencia L a := by
    rw [hd,dk,dl,show marca v a = 0 from if_neg (Ne.symm ha)]
    omega
  refine ⟨L,1,?_,hL,hl,he,elimina v _ ?_,?_⟩
  · rw [hn,hk]
    simp [L]
  · intro x
    simp_rw [hp,pk,Function.update_self,Function.update_of_ne hu,Function.update_of_ne hw,
      pesoLibre hz]
    have el : peso L x = (Aᵀ*B) (x u) (x w) * peso K x := by simp [L,peso]
    rw [one_mul,el,Matrix.mul_apply,sum_mul]
    exact sum_congr rfl fun _ _ => by rw [Matrix.transpose_apply,mul_assoc]
  · rw [abs_one,one_mul,Nat.cast_le]
    apply card_le_card_of_injOn (fun c => Function.update c v (c u))
    · intro c hc'
      obtain ⟨h₃,h₄⟩ := enPaleta.mp hc'
      have hm : c u = c w ∧ conformes K c := by simpa [L,conformes] using h₃
      refine enPaleta.mpr ⟨(hc _).mpr ⟨?_,(ck _).mpr ⟨?_,sigue hz hm.2 _⟩⟩,?_⟩
      · rw [Function.update_self,Function.update_of_ne hu]
      · rw [Function.update_self,Function.update_of_ne hw,hm.1]
      · intro a ha
        have e : a ≠ v := by intro e; subst a; contradiction
        rw [Function.update_of_ne e]
        exact h₄ a ((he a e) ▸ ha)
    · intro c hc' d hd' eq
      exact (conserva hl hc' hd' eq).1

theorem cuentaActivos (hv : valencia G v = 2) (hz : valencia H v = 0)
    (he : ∀ w, w ≠ v → valencia G w = valencia H w) :
    (activos G).card = (activos H).card + 1 := by
  have h : activos G = insert v (activos H) := by
    ext w
    by_cases hw : w = v
    · subst w
      simp [activos,hv]
    · simp [activos,hw,he w hw]
  rw [h,card_insert_of_not_mem (by simp [activos,hz])]

theorem ramifica (hd : sinHojas G) (h : ¬ ∃ v, valencia G v = 2) :
    3*(activos G).card ≤ 2*G.card := by
  calc
    _ = ∑ _ ∈ activos G, 3 := by simp [mul_comm]
    _ ≤ ∑ w ∈ activos G, valencia G w := by
      refine sum_le_sum fun w hw => ?_
      have h₀ := (mem_filter.mp hw).2
      have h₂ : valencia G w ≠ 2 := fun he => h ⟨w,he⟩
      have hh := hd w
      omega
    _ ≤ ∑ w, valencia G w := sum_le_sum_of_subset (subset_univ _)
    _ = _ := sumaGrados G

omit [Fintype V] in
theorem moduloPeso (hu : 1 ≤ U) (hg : validas G U) (x : V → Fin s) :
    |peso G x| ≤ (U/s)^G.card := by
  induction G using Multiset.induction_on with
  | empty => simp [peso]
  | cons e G ih =>
    have h := (hg e (Multiset.mem_cons_self _ _)).par (x e.ini) (x e.fin)
    have hp : peso (e ::ₘ G) x = e.mat (x e.ini) (x e.fin) * peso G x := by simp [peso]
    have h₀ : 0 ≤ U := by linarith
    rw [hp,abs_mul,Multiset.card_cons,pow_succ']
    exact mul_le_mul h (ih (fun a ha => hg a (Multiset.mem_cons_of_mem ha))) (abs_nonneg _)
      (by positivity)

theorem potencia (hs : 0 < s) (hu : 1 ≤ U) {m a : ℕ} (hm : 3*a ≤ 2*m) :
    (U/(s:ℝ))^m * (s:ℝ)^a ≤ (U^3/s)^(m-a) := by
  have h : a ≤ m := by omega
  have hp : (0:ℝ) < s := by positivity
  rw [div_pow,div_pow,← pow_mul,show (s:ℝ)^m = (s:ℝ)^(m-a)*(s:ℝ)^a by
    rw [← pow_add,Nat.sub_add_cancel h]]
  have e : U^m / ((s:ℝ)^(m-a)*s^a)*s^a = U^m / (s:ℝ)^(m-a) := by field_simp; ring
  rw [e]
  exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hu (by omega)) (by positivity)

/-- Cada contracción consume una arista y un vértice activo. Multiplicar
por s a cada paso evita cambiar el tipo de las asignaciones de índices. -/
theorem cotaRed (hs : 0 < s) (hu : 1 ≤ U) (hr : U ≤ (r:ℝ)+1)
    (hg : validas G U) (hd : sinHojas G) :
    |suma G| * (s:ℝ)^(activos G).card ≤
      (paleta r G).card * ((s:ℝ)^Fintype.card V * (U^3/s)^(G.card-(activos G).card)) := by
  have hU : 0 ≤ U := by linarith
  generalize hn : G.card = n
  induction n using Nat.strong_induction_on generalizing G with
  | h n ih =>
    by_cases h : ∃ v, valencia G v = 2
    · obtain ⟨v,hv⟩ := h
      obtain ⟨H,t,hc,hH,hz,he,hZ,hp⟩ := reduce hs hr hg hv
      have ha := cuentaActivos hv hz he
      have hd' : sinHojas H := by
        intro w
        by_cases hw : w = v
        · exact Or.inl (hw.symm ▸ hz)
        · rw [← he w hw]
          exact hd w
      have h₀ := ih H.card (by omega) hH hd' rfl
      have e := congrArg abs hZ
      rw [abs_mul,Nat.abs_cast,abs_mul] at e
      rw [ha,pow_succ',← mul_assoc,mul_comm |suma G|,e,mul_assoc,
        show n-((activos H).card+1) = H.card-(activos H).card by omega]
      refine (mul_le_mul_of_nonneg_left h₀ (abs_nonneg t)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hp (by positivity)
    · have he : 1 ≤ ((paleta r G).card:ℝ) := by
        have hp : (paleta r G).Nonempty := ⟨fun _ => 0,enPaleta.mpr (by simp [conformes])⟩
        exact_mod_cast (show 1 ≤ (paleta r G).card from card_pos.mpr hp)
      have hl : |suma G| ≤ (s:ℝ)^Fintype.card V * (U/s)^G.card := by
        refine (abs_sum_le_sum_abs _ _).trans
          ((sum_le_sum fun x _ => moduloPeso hu hg x).trans_eq ?_)
        simp [sum_const,nsmul_eq_mul,Fintype.card_fun]
      rw [← hn]
      refine (mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (s:ℝ)^(activos G).card)).trans ?_
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left (potencia hs hu (ramifica hd h)) (by positivity)).trans
        (le_mul_of_one_le_left (by positivity) he)

end
end ReinasRamas.Camino

namespace ReinasRamas.Camino
open Finset ReinasFibras.Hoja ReinasDiscos.Ancla ReinasComponentes.Llegada
open scoped Classical Matrix Matrix.L2OpNorm
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 2500

variable {s r j : ℕ} {C ρ U δ : ℝ} {D : Fin s → Fin s → ℝ}

open Equiv.Perm ReinasRamas.Color

variable {σ τ : Orden j}

abbrev Nodo (σ : Orden j) := ↥(σ.cycleFactorsFinset)
abbrev Vertice (σ τ : Orden j) := Nodo σ ⊕ Nodo τ

def ciclo (hσ : ∀ i, σ i ≠ i) (i : Fin j) : Nodo σ :=
  ⟨σ.cycleOf i,cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr (hσ i))⟩

theorem todos (hσ : ∀ i, σ i ≠ i) : Function.Surjective (ciclo hσ) := by
  rintro ⟨c,hc⟩
  obtain ⟨i,hi⟩ := (mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support
  exact ⟨i,Subtype.ext (cycle_is_cycleOf hi hc).symm⟩

theorem sucesor (hσ : ∀ i, σ i ≠ i) (i : Fin j) : ciclo hσ (σ i) = ciclo hσ i :=
  Subtype.ext (sameCycle_apply_left.mpr (SameCycle.refl σ i)).cycleOf_eq

theorem claseCiclo (hσ : ∀ i, σ i ≠ i) (a : Nodo σ) :
    (univ.filter fun i => ciclo hσ i = a) = a.val.support := by
  ext i
  simp only [mem_filter,mem_univ,true_and]
  rw [← eq_cycleOf_of_mem_cycleFactorsFinset_iff σ a.val a.property i]
  exact ⟨fun h => (congrArg Subtype.val h).symm,fun h => Subtype.ext h.symm⟩

theorem largoTres (hσ : ∀ i, σ i ≠ i) (i : Fin j) (hne : σ (σ i) ≠ i) :
    (ciclo hσ i).val.support.card ≠ 2 := by
  rw [← claseCiclo hσ]
  have ht : ({σ (σ i),σ i,i} : Finset (Fin j)).card = 3 := by
    simp [hσ i,hne,hσ (σ i)]
  have hi : ({σ (σ i),σ i,i} : Finset (Fin j)) ⊆
      univ.filter (fun k => ciclo hσ k = ciclo hσ i) := by
    intro k hk
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl|rfl <;> simp [sucesor]
  have h := card_le_card hi
  rw [ht] at h
  omega

theorem desciende {α : Type} (hσ : ∀ i, σ i ≠ i) (f : Fin j → α)
    (hf : ∀ i, f (σ i) = f i) :
    ∃ g : Nodo σ → α, ∀ i, g (ciclo hσ i) = f i := by
  let u := fun a => (todos hσ a).choose
  have hu (a) : ciclo hσ (u a) = a := (todos hσ a).choose_spec
  refine ⟨fun a => f (u a),?_⟩
  intro i
  have hh : σ.SameCycle i (u (ciclo hσ i)) :=
    (sameCycle_iff_cycleOf_eq_of_mem_support (mem_support.mpr (hσ i))
      (mem_support.mpr (hσ _))).mpr (congrArg Subtype.val (hu (ciclo hσ i)).symm)
  obtain ⟨n,hn⟩ := hh.exists_nat_pow_eq
  have h (m : ℕ) : f ((σ^m) i) = f i := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ',Equiv.Perm.mul_apply,hf,ih]
  exact (congrArg f hn.symm).trans (h n)

variable (hσ : ∀ i, σ i ≠ i) (hτ : ∀ i, τ i ≠ i)

def arista (A : Mat s) (i : Fin j) : Arista (Vertice σ τ) s :=
  ⟨Sum.inl (ciclo hσ i),Sum.inr (ciclo hτ i),A⟩

def red (A : Mat s) := (univ (α:=Fin j)).val.map (arista hσ hτ A)

theorem tam (A : Mat s) : (red hσ hτ A).card = j := by
  simp [red]

theorem todas {A : Mat s} (hA : Regular A U) : validas (red hσ hτ A) U := by
  intro e he
  obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp he
  exact hA

theorem izquierda (A : Mat s) (a : Nodo σ) :
    valencia (red hσ hτ A) (Sum.inl a) = a.val.support.card := by
  rw [← claseCiclo hσ a]
  have eq : valencia (red hσ hτ A) (Sum.inl a) = ∑ i, if ciclo hσ i = a then 1 else 0 := by
    simp only [valencia,red,Multiset.map_map,Function.comp_def,arista,marca,
      Sum.inl.injEq,reduceCtorEq,if_false,add_zero]
    unfold Finset.sum
    apply congrArg Multiset.sum
    apply Multiset.map_congr rfl
    intro i _
    split_ifs <;> rfl
  rw [eq,← sum_filter]
  simp

theorem derecha (A : Mat s) (a : Nodo τ) :
    valencia (red hσ hτ A) (Sum.inr a) = a.val.support.card := by
  rw [← claseCiclo hτ a]
  have eq : valencia (red hσ hτ A) (Sum.inr a) = ∑ i, if ciclo hτ i = a then 1 else 0 := by
    simp only [valencia,red,Multiset.map_map,Function.comp_def,arista,marca,
      Sum.inr.injEq,reduceCtorEq,if_false,zero_add]
    unfold Finset.sum
    apply congrArg Multiset.sum
    apply Multiset.map_congr rfl
    intro i _
    split_ifs <;> rfl
  rw [eq,← sum_filter]
  simp

theorem completos (A : Mat s) (v : Vertice σ τ) : 2 ≤ valencia (red hσ hτ A) v := by
  rcases v with a|a
  · rw [izquierda]
    exact (mem_cycleFactorsFinset_iff.mp a.property).1.two_le_card_support
  · rw [derecha]
    exact (mem_cycleFactorsFinset_iff.mp a.property).1.two_le_card_support

theorem todosActivos (A : Mat s) :
    activos (red hσ hτ A) = univ := by
  ext v
  have h := completos hσ hτ A v
  simp only [activos,mem_filter,mem_univ,true_and,iff_true]
  omega

theorem numeroVertices (σ τ : Orden j) :
    Fintype.card (Vertice σ τ) = σ.cycleType.card + τ.cycleType.card := by
  simp [Vertice,Nodo,cycleType_def]

theorem coloresLe (A : Mat s) (r : ℕ) :
    ((paleta r (red hσ hτ A)).card:ℝ) ≤ colores r σ τ := by
  unfold colores
  rw [Nat.cast_le]
  let asigna := fun c : Vertice σ τ → Fin (r+1) => fun i => c (Sum.inl (ciclo hσ i))
  have comun (c : Vertice σ τ → Fin (r+1)) (hc : c ∈ paleta r (red hσ hτ A)) (i : Fin j) :
      asigna c i = c (Sum.inr (ciclo hτ i)) := by
    exact (enPaleta.mp hc).1 (arista hσ hτ A i)
      (Multiset.mem_map.mpr ⟨i,mem_univ _,rfl⟩)
  apply card_le_card_of_injOn asigna
  · intro c hc
    refine enComunes.mpr ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
    · intro i
      simp only [asigna,sucesor]
    · intro i hi
      exact (enPaleta.mp hc).2 (Sum.inl (ciclo hσ i))
        (by rw [izquierda]; exact largoTres hσ i hi)
    · intro i
      rw [comun c hc,comun c hc i,sucesor]
    · intro i hi
      rw [comun c hc]
      exact (enPaleta.mp hc).2 (Sum.inr (ciclo hτ i))
        (by rw [derecha]; exact largoTres hτ i hi)
  · intro c hc d hd he
    funext v
    rcases v with a|a
    · obtain ⟨i,rfl⟩ := todos hσ a
      exact congrFun he i
    · obtain ⟨i,rfl⟩ := todos hτ a
      exact (comun c hc i).symm.trans ((congrFun he i).trans (comun d hd i))

def asignacion (x : Vertice σ τ → Fin s) : Lista s j :=
  (fun i => x (Sum.inl (ciclo hσ i)),fun i => x (Sum.inr (ciclo hτ i)))

theorem asignacionFiel : Function.Injective (asignacion (s:=s) hσ hτ) := by
  intro x y he
  funext v
  rcases v with a|a
  · obtain ⟨i,rfl⟩ := todos hσ a
    exact congrFun (congrArg Prod.fst he) i
  · obtain ⟨i,rfl⟩ := todos hτ a
    exact congrFun (congrArg Prod.snd he) i

def listasFijas (s : ℕ) (σ τ : Orden j) := univ.filter fun p : Lista s j =>
  (∀ i, p.1 (σ i) = p.1 i) ∧ ∀ i, p.2 (τ i) = p.2 i

theorem asignaciones :
    (∑ p ∈ listasFijas s σ τ, pesoLista D p) =
      ∑ x : Vertice σ τ → Fin s, pesoLista D (asignacion hσ hτ x) := by
  symm
  apply sum_bij (fun x _ => asignacion hσ hτ x)
  · intro x _
    simp [listasFijas,asignacion,sucesor]
  · intro x _ y _ h
    exact asignacionFiel hσ hτ h
  · rintro ⟨u,v⟩ hp
    obtain ⟨hu,hv⟩ := (mem_filter.mp hp).2
    obtain ⟨f,hf⟩ := desciende hσ u hu
    obtain ⟨g,hg⟩ := desciende hτ v hv
    exact ⟨Sum.elim f g,mem_univ _,Prod.ext (funext hf) (funext hg)⟩
  · exact fun _ _ => rfl

theorem condicion (x : Fin j → Fin s) (σ : Orden j) :
    respeta x σ = if ∀ i, x (σ i) = x i then (1:ℝ) else 0 := by
  by_cases h : ∀ i, x (σ i) = x i
  · simp [respeta,h]
  rw [if_neg h]
  obtain ⟨i,hi⟩ := not_forall.mp h
  unfold respeta
  apply prod_eq_zero (mem_univ i)
  exact if_neg hi

theorem eliminaNoFijas (D : Fin s → Fin s → ℝ) (σ τ : Orden j) :
    grafo D σ τ = ∑ p ∈ listasFijas s σ τ, pesoLista D p := by
  rw [grafo,listasFijas,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  rw [condicion,condicion]
  by_cases ha : ∀ i, p.1 (σ i) = p.1 i <;>
    by_cases hb : ∀ i, p.2 (τ i) = p.2 i <;> simp [ha,hb]

theorem pesoRed (hδ : 0 < δ) (x : Vertice σ τ → Fin s) :
    pesoLista D (asignacion hσ hτ x) = δ^j * peso (red hσ hτ (base D δ)) x := by
  have he : peso (red hσ hτ (base D δ)) x =
      ∏ i, centrada D (pares (asignacion hσ hτ x) i) / δ := by
    simp only [peso,red,Multiset.map_map,Function.comp_def,arista,base,Matrix.of_apply,
      pares,asignacion,Finset.prod]
  rw [he,prod_div_distrib,prod_const,card_univ,Fintype.card_fin,
    mul_div_cancel₀ _ (pow_ne_zero _ hδ.ne')]
  rfl

theorem universos {α : Type} {i k : Fintype α} : @Finset.univ α i = @Finset.univ α k := by
  rw [Subsingleton.elim i k]

theorem identidad (hδ : 0 < δ) :
    grafo D σ τ = δ^j * suma (red hσ hτ (base D δ)) := by
  rw [eliminaNoFijas,asignaciones hσ hτ,suma,mul_sum]
  exact sum_congr universos (fun x _ => pesoRed hσ hτ hδ x)

/-- La potencia de s usa exactamente el exceso. Cada componente
puramente circular queda pagada por una opción independiente de color. -/
theorem grafoAcotado (hD : Clase D C ρ) (hδ : 0 < δ) (hρ : ρ ≤ δ)
    (hu : 1 ≤ U) (hc : (C/δ)^2 ≤ U) (hr : U ≤ (r:ℝ)+1) {σ τ : Orden j}
    (hsig : ∀ i, σ i ≠ i) (htau : ∀ i, τ i ≠ i) :
    |grafo D σ τ| ≤ colores r σ τ * δ^j * (U^3/(s:ℝ))^(j-σ.cycleType.card-τ.cycleType.card) := by
  let G := red hsig htau (base D δ)
  have h₁ : validas G U := todas hsig htau (caminoBase hD hδ hρ hu hc)
  have h₂ : sinHojas G := fun v => Or.inr (completos hsig htau _ v)
  have h := cotaRed hD.tam hu hr h₁ h₂
  have ha : (activos G).card = Fintype.card (Vertice σ τ) := by
    rw [show activos G = univ from todosActivos hsig htau _,card_univ]
  have hm : G.card = j := tam hsig htau _
  rw [ha,hm,mul_left_comm ((paleta r G).card:ℝ),mul_comm |suma G|] at h
  have hp : (0:ℝ) < s := by exact_mod_cast hD.tam
  have he := le_of_mul_le_mul_left h (by positivity)
  rw [numeroVertices,Nat.sub_add_eq] at he
  rw [identidad hsig htau hδ,abs_mul,abs_of_pos (pow_pos hδ _),mul_comm (colores r σ τ),
    mul_assoc]
  have hU : 0 ≤ U := by linarith
  exact mul_le_mul_of_nonneg_left (he.trans
    (mul_le_mul_of_nonneg_right (coloresLe hsig htau _ r) (by positivity))) (by positivity)

end
end ReinasRamas.Camino
