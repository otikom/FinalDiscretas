"""
Algoritmos de Grafos - Interfaz Gráfica Mejorada
Kaufmann y Malgrange (Multiplicación Latina), Fleury, Hierholzer
Con tema oscuro, validación y matrices separadas
"""

import tkinter as tk
from tkinter import ttk, scrolledtext, messagebox
from collections import defaultdict, deque
import networkx as nx
import matplotlib.pyplot as plt
from matplotlib.backends.backend_tkagg import FigureCanvasTkAgg
from matplotlib.figure import Figure
import copy


# ==================== VALIDACIONES ====================

class Validador:
    @staticmethod
    def es_dag(matriz, n):
        """Verifica si es un grafo acíclico dirigido"""
        visitado = [False] * n
        rec_stack = [False] * n

        def tiene_ciclo(v):
            visitado[v] = True
            rec_stack[v] = True

            for u in range(n):
                if matriz[v][u] > 0:
                    if not visitado[u]:
                        if tiene_ciclo(u):
                            return True
                    elif rec_stack[u]:
                        return True

            rec_stack[v] = False
            return False

        for i in range(n):
            if not visitado[i]:
                if tiene_ciclo(i):
                    return False
        return True

    @staticmethod
    def tiene_nodo_inicial_final(matriz, n):
        """Verifica que exista nodo inicial y final"""
        tiene_predecesor = [False] * n
        tiene_sucesor = [False] * n

        for i in range(n):
            for j in range(n):
                if matriz[i][j] > 0:
                    tiene_predecesor[j] = True
                    tiene_sucesor[i] = True

        nodo_inicial = any(not tiene_predecesor[i] for i in range(n))
        nodo_final = any(not tiene_sucesor[i] for i in range(n))

        return nodo_inicial, nodo_final

    @staticmethod
    def es_conexo(matriz, n, dirigido):
        """Verifica si el grafo es conexo"""
        visitados = [False] * n

        # Encontrar primer nodo con aristas
        inicio = -1
        for i in range(n):
            if any(matriz[i][j] > 0 or matriz[j][i] > 0 for j in range(n)):
                inicio = i
                break

        if inicio == -1:
            return False

        # BFS
        cola = deque([inicio])
        visitados[inicio] = True
        count = 1

        while cola:
            v = cola.popleft()
            for u in range(n):
                if not visitados[u]:
                    if dirigido:
                        if matriz[v][u] > 0 or matriz[u][v] > 0:
                            visitados[u] = True
                            cola.append(u)
                            count += 1
                    else:
                        if matriz[v][u] > 0:
                            visitados[u] = True
                            cola.append(u)
                            count += 1

        # Contar nodos con aristas
        nodos_activos = sum(1 for i in range(n)
                            if any(matriz[i][j] > 0 or matriz[j][i] > 0 for j in range(n)))

        return count == nodos_activos

    @staticmethod
    def es_euleriano(matriz, n, dirigido):
        """Verifica si el grafo es euleriano"""
        if dirigido:
            grado_entrada = [0] * n
            grado_salida = [0] * n

            for i in range(n):
                for j in range(n):
                    if matriz[i][j] > 0:
                        grado_salida[i] += 1
                        grado_entrada[j] += 1

            inicio_camino = 0
            fin_camino = 0

            for i in range(n):
                diff = grado_salida[i] - grado_entrada[i]
                if diff == 1:
                    inicio_camino += 1
                elif diff == -1:
                    fin_camino += 1
                elif diff != 0:
                    return False, "Más de 2 vértices con grados desbalanceados"

            if inicio_camino == 0 and fin_camino == 0:
                return True, "Circuito euleriano"
            elif inicio_camino == 1 and fin_camino == 1:
                return True, "Camino euleriano"
            else:
                return False, "No cumple condiciones eulerianas"
        else:
            grados = [sum(matriz[i]) for i in range(n)]
            grados_impares = sum(1 for g in grados if g % 2 != 0)

            if grados_impares == 0:
                return True, "Circuito euleriano"
            elif grados_impares == 2:
                return True, "Camino euleriano"
            else:
                return False, f"{grados_impares} vértices con grado impar (necesita 0 o 2)"


# ==================== ALGORITMOS ====================

class AlgoritmoKaufmann:
    """
    Algoritmo de Kaufmann y Malgrange
    Encuentra caminos hamiltonianos mediante multiplicación latina de matrices
    """

    @staticmethod
    def crear_matriz_inicial(matriz, etiquetas):
        """
        Crea H1: matriz con elementos 'ij' donde hay aristas
        Los lazos (diagonal) se eliminan (quedan en 0)
        """
        n = len(matriz)
        H = [[[] for _ in range(n)] for _ in range(n)]

        for i in range(n):
            for j in range(n):
                if i != j and matriz[i][j] > 0:  # No lazos
                    # Crear cadena 'ij' usando etiquetas
                    H[i][j] = [etiquetas[i] + etiquetas[j]]

        return H

    @staticmethod
    def multiplicacion_latina(H1, H2, n):
        """
        Realiza la multiplicación latina: H1 · H2
        Regla: (H1 · H2)[i][j] = concatenación de H1[i][k] con H2[k][j]
        donde el último elemento de H1[i][k] coincide con el primero de H2[k][j]
        """
        resultado = [[[] for _ in range(n)] for _ in range(n)]

        for i in range(n):
            for j in range(n):
                caminos = []
                for k in range(n):
                    # Para cada camino en H1[i][k]
                    for camino1 in H1[i][k]:
                        # Para cada camino en H2[k][j]
                        for camino2 in H2[k][j]:
                            # Verificar que el último de camino1 == primero de camino2
                            if len(camino1) > 0 and len(camino2) > 0:
                                ultimo = camino1[-1]
                                primero = camino2[0]
                                if ultimo == primero:
                                    # Concatenar sin repetir el vértice intermedio
                                    nuevo_camino = camino1 + camino2[1:]
                                    # Evitar ciclos (no repetir vértices excepto en extremos)
                                    if AlgoritmoKaufmann.es_camino_simple(nuevo_camino):
                                        caminos.append(nuevo_camino)

                resultado[i][j] = caminos

        return resultado

    @staticmethod
    def es_camino_simple(camino):
        """Verifica que no haya vértices repetidos en el camino"""
        return len(camino) == len(set(camino))

    @staticmethod
    def matriz_a_string(H, etiquetas):
        """Convierte la matriz H a string legible"""
        n = len(H)
        lines = []

        for i in range(n):
            fila = []
            for j in range(n):
                if len(H[i][j]) == 0:
                    fila.append("0")
                else:
                    # Unir múltiples caminos con coma
                    caminos_str = ", ".join(H[i][j])
                    fila.append(caminos_str)
            lines.append(fila)

        return lines

    @staticmethod
    def ejecutar(matriz, etiquetas, text_widget):
        text_widget.delete(1.0, tk.END)
        text_widget.insert(tk.END, "=" * 70 + "\n")
        text_widget.insert(tk.END, "KAUFMANN Y MALGRANGE - CAMINOS HAMILTONIANOS\n")
        text_widget.insert(tk.END, "Multiplicación Latina de Matrices\n")
        text_widget.insert(tk.END, "=" * 70 + "\n\n")

        n = len(matriz)

        # Paso 1: Crear H1
        text_widget.insert(tk.END, "PASO 1: Crear matriz H1\n")
        text_widget.insert(tk.END, "-" * 70 + "\n")
        text_widget.insert(tk.END, "Reemplazar cada arista {i,j} por 'ij' (eliminar lazos)\n\n")

        H1 = AlgoritmoKaufmann.crear_matriz_inicial(matriz, etiquetas)

        # Mostrar H1
        text_widget.insert(tk.END, "H1 =\n")
        H1_str = AlgoritmoKaufmann.matriz_a_string(H1, etiquetas)
        for i, fila in enumerate(H1_str):
            text_widget.insert(tk.END, f"  {etiquetas[i]}: [{', '.join(f'{x:>10}' for x in fila)}]\n")
        text_widget.insert(tk.END, "\n")

        # Paso 2-4: Multiplicaciones sucesivas
        text_widget.insert(tk.END, "PASOS 2-4: Multiplicaciones latinas sucesivas\n")
        text_widget.insert(tk.END, "-" * 70 + "\n")
        text_widget.insert(tk.END, f"Se realizarán {n - 1} multiplicaciones (hasta H{n - 1})\n\n")

        Hr = H1
        r = 1

        while r < n - 1:
            text_widget.insert(tk.END, f"📊 Calculando H{r + 1} = H{r} · H1\n")
            text_widget.insert(tk.END, "-" * 70 + "\n")

            Hr_next = AlgoritmoKaufmann.multiplicacion_latina(Hr, H1, n)
            r += 1

            # Mostrar Hr
            text_widget.insert(tk.END, f"H{r} =\n")
            Hr_str = AlgoritmoKaufmann.matriz_a_string(Hr_next, etiquetas)
            for i, fila in enumerate(Hr_str):
                text_widget.insert(tk.END, f"  {etiquetas[i]}: [{', '.join(f'{x:>10}' for x in fila)}]\n")
            text_widget.insert(tk.END, "\n")

            Hr = Hr_next

        # Resultado final
        text_widget.insert(tk.END, "=" * 70 + "\n")
        text_widget.insert(tk.END, f"🎯 RESULTADO: Matriz H{n - 1} (Caminos Hamiltonianos)\n")
        text_widget.insert(tk.END, "=" * 70 + "\n\n")

        # Contar y mostrar caminos hamiltonianos
        total_caminos = 0
        for i in range(n):
            caminos_desde_i = []
            for j in range(n):
                for camino in Hr[i][j]:
                    if len(camino) == n:  # Camino hamiltoniano visita todos los vértices
                        caminos_desde_i.append(camino)
                        total_caminos += 1

            if caminos_desde_i:
                text_widget.insert(tk.END, f"Desde {etiquetas[i]}: {', '.join(caminos_desde_i)}\n")

        if total_caminos == 0:
            text_widget.insert(tk.END, "❌ No se encontraron caminos hamiltonianos\n")
        else:
            text_widget.insert(tk.END, f"\n✓ Total de caminos hamiltonianos: {total_caminos}\n")

        text_widget.insert(tk.END, "=" * 70 + "\n")


class AlgoritmoFleury:
    @staticmethod
    def ejecutar(matriz, etiquetas, text_widget):
        text_widget.delete(1.0, tk.END)
        text_widget.insert(tk.END, "=" * 60 + "\n")
        text_widget.insert(tk.END, "FLEURY - CIRCUITO EULERIANO\n")
        text_widget.insert(tk.END, "=" * 60 + "\n\n")

        n = len(matriz)
        grafo = [list(matriz[i]) for i in range(n)]

        text_widget.insert(tk.END, "PASO 1: Verificar si es euleriano\n")
        text_widget.insert(tk.END, "-" * 40 + "\n")

        grados_impares = sum(1 for i in range(n) if sum(grafo[i]) % 2 != 0)
        if grados_impares > 2:
            text_widget.insert(tk.END, "✗ ERROR: No es euleriano\n")
            return

        text_widget.insert(tk.END, "✓ El grafo es euleriano\n\n")

        # Encontrar inicio
        inicio = 0
        if grados_impares == 2:
            for i in range(n):
                if sum(grafo[i]) % 2 != 0:
                    inicio = i
                    break

        text_widget.insert(tk.END, f"PASO 2: Iniciar desde {etiquetas[inicio]}\n")
        text_widget.insert(tk.END, "-" * 40 + "\n\n")

        circuito = [etiquetas[inicio]]
        actual = inicio
        paso = 1

        text_widget.insert(tk.END, "PASO 3: Construir circuito (evitando puentes)\n")
        text_widget.insert(tk.END, "-" * 40 + "\n")

        while sum(sum(grafo[i]) for i in range(n)) > 0:
            encontrado = False
            for v in range(n):
                if grafo[actual][v] > 0:
                    grafo[actual][v] -= 1
                    grafo[v][actual] -= 1

                    es_puente = not AlgoritmoFleury.es_conexo(grafo, actual, n)

                    grafo[actual][v] += 1
                    grafo[v][actual] += 1

                    if not es_puente or sum(grafo[actual]) == 1:
                        grafo[actual][v] -= 1
                        grafo[v][actual] -= 1
                        circuito.append(etiquetas[v])
                        text_widget.insert(tk.END, f"  Paso {paso}: {etiquetas[actual]} → {etiquetas[v]}\n")
                        actual = v
                        paso += 1
                        encontrado = True
                        break

            if not encontrado:
                break

        text_widget.insert(tk.END, "\n" + "=" * 60 + "\n")
        text_widget.insert(tk.END, "CIRCUITO ENCONTRADO:\n")
        text_widget.insert(tk.END, " → ".join(circuito) + "\n")
        text_widget.insert(tk.END, f"\nTotal de aristas: {len(circuito) - 1}\n")
        text_widget.insert(tk.END, "=" * 60 + "\n")

    @staticmethod
    def es_conexo(grafo, inicio, n):
        visitados = [False] * n
        pila = [inicio]
        count = 0

        while pila:
            v = pila.pop()
            if not visitados[v] and sum(grafo[v]) > 0:
                visitados[v] = True
                count += 1
                for u in range(n):
                    if grafo[v][u] > 0 and not visitados[u]:
                        pila.append(u)

        return count == sum(1 for i in range(n) if sum(grafo[i]) > 0)


class AlgoritmoHierholzer:
    @staticmethod
    def ejecutar(matriz, etiquetas, text_widget):
        text_widget.delete(1.0, tk.END)
        text_widget.insert(tk.END, "=" * 60 + "\n")
        text_widget.insert(tk.END, "HIERHOLZER - CIRCUITO EULERIANO\n")
        text_widget.insert(tk.END, "=" * 60 + "\n\n")

        n = len(matriz)
        grafo = [list(matriz[i]) for i in range(n)]

        text_widget.insert(tk.END, "PASO 1: Encontrar vértice inicial\n")
        text_widget.insert(tk.END, "-" * 40 + "\n")

        inicio = 0
        for i in range(n):
            if sum(grafo[i]) > 0:
                inicio = i
                break

        text_widget.insert(tk.END, f"✓ Inicio: {etiquetas[inicio]}\n\n")

        text_widget.insert(tk.END, "PASO 2: Construir circuito usando pila\n")
        text_widget.insert(tk.END, "-" * 40 + "\n\n")

        pila = [inicio]
        circuito = []
        paso = 1

        while pila:
            v = pila[-1]
            encontrado = False

            for u in range(n):
                if grafo[v][u] > 0:
                    text_widget.insert(tk.END, f"  Paso {paso}: {etiquetas[v]} → {etiquetas[u]}\n")
                    pila.append(u)
                    grafo[v][u] -= 1
                    grafo[u][v] -= 1
                    paso += 1
                    encontrado = True
                    break

            if not encontrado:
                circuito.append(etiquetas[pila.pop()])

        circuito.reverse()

        text_widget.insert(tk.END, "\n" + "=" * 60 + "\n")
        text_widget.insert(tk.END, "CIRCUITO ENCONTRADO:\n")
        text_widget.insert(tk.END, " → ".join(circuito) + "\n")
        text_widget.insert(tk.END, f"\nTotal de aristas: {len(circuito) - 1}\n")
        text_widget.insert(tk.END, "=" * 60 + "\n")


# ==================== INTERFAZ GRÁFICA ====================

class InterfazGrafos:
    def __init__(self, root):
        self.root = root
        self.root.title("Algoritmos de Grafos - Examen")
        self.root.geometry("1400x900")

        # Tema oscuro
        self.bg_color = "#1e1e1e"
        self.fg_color = "#ffffff"
        self.entry_bg = "#2d2d2d"
        self.button_bg = "#0d47a1"

        self.root.configure(bg=self.bg_color)

        self.n = 4
        self.matriz_adyacencia = []
        self.matriz_pesos = []
        self.etiquetas_entries = []
        self.matriz_entries = []
        self.modo_actual = "adyacencia"

        self.crear_interfaz()

    def crear_interfaz(self):
        # Frame principal con dos columnas
        main_frame = tk.Frame(self.root, bg=self.bg_color)
        main_frame.pack(fill=tk.BOTH, expand=True, padx=10, pady=10)

        # Columna izquierda
        left_frame = tk.Frame(main_frame, bg=self.bg_color)
        left_frame.pack(side=tk.LEFT, fill=tk.BOTH, expand=True, padx=(0, 5))

        # Columna derecha
        right_frame = tk.Frame(main_frame, bg=self.bg_color)
        right_frame.pack(side=tk.RIGHT, fill=tk.BOTH, expand=True, padx=(5, 0))

        # === COLUMNA IZQUIERDA ===

        # Frame configuración
        frame_config = tk.Frame(left_frame, bg=self.bg_color)
        frame_config.pack(pady=10)

        tk.Label(frame_config, text="Tamaño matriz:", font=("Arial", 11),
                 bg=self.bg_color, fg=self.fg_color).pack(side=tk.LEFT, padx=5)

        self.tamano_var = tk.StringVar(value="4")
        tamano_spin = tk.Spinbox(frame_config, from_=2, to=10, textvariable=self.tamano_var,
                                 width=5, font=("Arial", 11), bg=self.entry_bg, fg=self.fg_color,
                                 buttonbackground=self.entry_bg)
        tamano_spin.pack(side=tk.LEFT, padx=5)

        tk.Button(frame_config, text="Generar Matriz", command=self.generar_matriz,
                  bg="#4CAF50", fg="white", font=("Arial", 10, "bold"),
                  cursor="hand2").pack(side=tk.LEFT, padx=10)

        tk.Label(frame_config, text="Etiquetas:", font=("Arial", 11),
                 bg=self.bg_color, fg=self.fg_color).pack(side=tk.LEFT, padx=5)

        self.tipo_etiqueta = tk.StringVar(value="Letras")
        tk.Radiobutton(frame_config, text="Letras", variable=self.tipo_etiqueta,
                       value="Letras", font=("Arial", 10), bg=self.bg_color,
                       fg=self.fg_color, selectcolor=self.entry_bg).pack(side=tk.LEFT)
        tk.Radiobutton(frame_config, text="Números", variable=self.tipo_etiqueta,
                       value="Números", font=("Arial", 10), bg=self.bg_color,
                       fg=self.fg_color, selectcolor=self.entry_bg).pack(side=tk.LEFT)

        # Checkbox para dirigido/no dirigido
        self.es_dirigido = tk.BooleanVar(value=False)
        tk.Checkbutton(frame_config, text="Grafo Dirigido", variable=self.es_dirigido,
                       font=("Arial", 10), bg=self.bg_color, fg=self.fg_color,
                       selectcolor=self.entry_bg, activebackground=self.bg_color,
                       activeforeground=self.fg_color).pack(side=tk.LEFT, padx=10)

        # Pestañas para Adyacencia/Pesos
        frame_tabs = tk.Frame(left_frame, bg=self.bg_color)
        frame_tabs.pack(pady=5)

        self.btn_adyacencia = tk.Button(frame_tabs, text="📊 Matriz Adyacencia",
                                        command=lambda: self.cambiar_modo("adyacencia"),
                                        bg="#1565C0", fg="white", font=("Arial", 10, "bold"),
                                        width=20, cursor="hand2")
        self.btn_adyacencia.pack(side=tk.LEFT, padx=5)

        self.btn_pesos = tk.Button(frame_tabs, text="⚖️ Matriz Pesos",
                                   command=lambda: self.cambiar_modo("pesos"),
                                   bg="#424242", fg="white", font=("Arial", 10, "bold"),
                                   width=20, cursor="hand2")
        self.btn_pesos.pack(side=tk.LEFT, padx=5)

        # Label indicador
        self.label_modo = tk.Label(left_frame, text="MATRIZ DE ADYACENCIA (0 o 1)",
                                   font=("Arial", 10, "bold"), bg=self.bg_color,
                                   fg="#4CAF50")
        self.label_modo.pack(pady=5)

        # Frame matriz
        self.frame_matriz = tk.Frame(left_frame, bg=self.bg_color)
        self.frame_matriz.pack(pady=10)

        # Botón visualizar grafo
        tk.Button(left_frame, text="🔍 VISUALIZAR GRAFO", command=self.dibujar_grafo,
                  bg="#9C27B0", fg="white", font=("Arial", 12, "bold"),
                  cursor="hand2", height=2).pack(pady=10)

        # Frame botones algoritmos
        frame_botones = tk.Frame(left_frame, bg=self.bg_color)
        frame_botones.pack(pady=10)

        tk.Button(frame_botones, text="KAUFMANN\n(Hamiltonianos)", command=self.ejecutar_kaufmann,
                  bg="#2196F3", fg="white", font=("Arial", 11, "bold"),
                  width=15, height=2, cursor="hand2").grid(row=0, column=0, padx=5, pady=5)
        tk.Button(frame_botones, text="FLEURY", command=self.ejecutar_fleury,
                  bg="#00BCD4", fg="white", font=("Arial", 11, "bold"),
                  width=15, height=2, cursor="hand2").grid(row=0, column=1, padx=5, pady=5)
        tk.Button(frame_botones, text="HIERHOLZER", command=self.ejecutar_hierholzer,
                  bg="#F44336", fg="white", font=("Arial", 11, "bold"),
                  width=15, height=2, cursor="hand2").grid(row=1, column=0, padx=5, pady=5, columnspan=2)

        # === COLUMNA DERECHA ===

        # Panel de resultados
        tk.Label(right_frame, text="📊 RESULTADOS DEL ALGORITMO",
                 font=("Arial", 13, "bold"), bg=self.bg_color,
                 fg="#4CAF50").pack(pady=10)

        self.text_resultados = scrolledtext.ScrolledText(
            right_frame,
            width=60,
            height=20,
            font=("Consolas", 10),
            bg="#0d1117",
            fg="#c9d1d9",
            insertbackground="white",
            wrap=tk.WORD
        )
        self.text_resultados.pack(fill=tk.BOTH, expand=True, padx=5, pady=5)

        # Frame para el grafo
        self.frame_grafo = tk.Frame(right_frame, bg=self.bg_color)
        self.frame_grafo.pack(fill=tk.BOTH, expand=True, pady=10)

        # Generar matriz inicial
        self.generar_matriz()

    def cambiar_modo(self, modo):
        """Cambia entre matriz de adyacencia y matriz de pesos"""
        if self.modo_actual == "adyacencia":
            self.guardar_matriz_actual(self.matriz_adyacencia)
        else:
            self.guardar_matriz_actual(self.matriz_pesos)

        self.modo_actual = modo

        if modo == "adyacencia":
            self.btn_adyacencia.config(bg="#1565C0")
            self.btn_pesos.config(bg="#424242")
            self.label_modo.config(text="MATRIZ DE ADYACENCIA (0 o 1)", fg="#4CAF50")
        else:
            self.btn_adyacencia.config(bg="#424242")
            self.btn_pesos.config(bg="#1565C0")
            self.label_modo.config(text="MATRIZ DE PESOS (valores numéricos)", fg="#FF9800")

        self.cargar_matriz_en_interfaz()

    def guardar_matriz_actual(self, destino):
        """Guarda la matriz actual en el destino especificado"""
        destino.clear()
        for i in range(self.n):
            fila = []
            for j in range(self.n):
                try:
                    val = float(self.matriz_entries[i][j].get())
                    fila.append(val)
                except:
                    fila.append(0)
            destino.append(fila)

    def cargar_matriz_en_interfaz(self):
        """Carga la matriz correspondiente al modo actual en la interfaz"""
        if self.modo_actual == "adyacencia":
            matriz_fuente = self.matriz_adyacencia
        else:
            matriz_fuente = self.matriz_pesos

        if not matriz_fuente or len(matriz_fuente) != self.n:
            matriz_fuente = [[0 for _ in range(self.n)] for _ in range(self.n)]
            if self.modo_actual == "adyacencia":
                self.matriz_adyacencia = matriz_fuente
            else:
                self.matriz_pesos = matriz_fuente

        for i in range(self.n):
            for j in range(self.n):
                self.matriz_entries[i][j].delete(0, tk.END)
                val = matriz_fuente[i][j]
                if val == int(val):
                    self.matriz_entries[i][j].insert(0, str(int(val)))
                else:
                    self.matriz_entries[i][j].insert(0, str(val))

    def generar_matriz(self):
        if hasattr(self, 'matriz_entries') and self.matriz_entries:
            if self.modo_actual == "adyacencia":
                self.guardar_matriz_actual(self.matriz_adyacencia)
            else:
                self.guardar_matriz_actual(self.matriz_pesos)

        for widget in self.frame_matriz.winfo_children():
            widget.destroy()

        self.n = int(self.tamano_var.get())

        if not self.matriz_adyacencia or len(self.matriz_adyacencia) != self.n:
            self.matriz_adyacencia = [[0 for _ in range(self.n)] for _ in range(self.n)]
        if not self.matriz_pesos or len(self.matriz_pesos) != self.n:
            self.matriz_pesos = [[0 for _ in range(self.n)] for _ in range(self.n)]

        self.etiquetas_entries = []
        self.matriz_entries = []

        if self.tipo_etiqueta.get() == "Letras":
            etiquetas_default = [chr(65 + i) for i in range(self.n)]
        else:
            etiquetas_default = [str(i) for i in range(self.n)]

        # Etiquetas superiores
        frame_etiquetas = tk.Frame(self.frame_matriz, bg=self.bg_color)
        frame_etiquetas.grid(row=0, column=1, columnspan=self.n)

        for i in range(self.n):
            entry = tk.Entry(frame_etiquetas, width=4, font=("Arial", 11, "bold"),
                             justify="center", bg="#1565C0", fg="white",
                             insertbackground="white")
            entry.insert(0, etiquetas_default[i])
            entry.grid(row=0, column=i, padx=2, pady=5)
            self.etiquetas_entries.append(entry)

        # Etiquetas laterales
        frame_etiquetas_lat = tk.Frame(self.frame_matriz, bg=self.bg_color)
        frame_etiquetas_lat.grid(row=1, column=0, rowspan=self.n)

        for i in range(self.n):
            entry = tk.Entry(frame_etiquetas_lat, width=4, font=("Arial", 11, "bold"),
                             justify="center", bg="#1565C0", fg="white",
                             insertbackground="white")
            entry.insert(0, etiquetas_default[i])
            entry.grid(row=i, column=0, padx=5, pady=2)

        # Matriz
        for i in range(self.n):
            fila = []
            for j in range(self.n):
                entry = tk.Entry(self.frame_matriz, width=4, font=("Arial", 10),
                                 justify="center", bg=self.entry_bg, fg=self.fg_color,
                                 insertbackground="white")
                entry.insert(0, "0")
                entry.grid(row=i + 1, column=j + 1, padx=2, pady=2)
                fila.append(entry)
            self.matriz_entries.append(fila)

        self.cargar_matriz_en_interfaz()

    def obtener_matriz(self):
        """Obtiene la matriz actual según el modo"""
        matriz = []
        for i in range(self.n):
            fila = []
            for j in range(self.n):
                try:
                    val = float(self.matriz_entries[i][j].get())
                    fila.append(val)
                except:
                    fila.append(0)
            matriz.append(fila)
        return matriz

    def obtener_etiquetas(self):
        return [entry.get() for entry in self.etiquetas_entries]

    def dibujar_grafo(self):
        for widget in self.frame_grafo.winfo_children():
            widget.destroy()

        if self.modo_actual == "adyacencia":
            self.guardar_matriz_actual(self.matriz_adyacencia)
        else:
            self.guardar_matriz_actual(self.matriz_pesos)

        matriz = self.matriz_pesos if self.matriz_pesos and any(
            any(row) for row in self.matriz_pesos) else self.matriz_adyacencia
        etiquetas = self.obtener_etiquetas()
        dirigido = self.es_dirigido.get()

        if dirigido:
            G = nx.DiGraph()
        else:
            G = nx.Graph()

        for i in range(self.n):
            G.add_node(etiquetas[i])

        for i in range(self.n):
            for j in range(self.n):
                if matriz[i][j] > 0:
                    G.add_edge(etiquetas[i], etiquetas[j], weight=matriz[i][j])

        plt.style.use('dark_background')
        fig = Figure(figsize=(6, 5), facecolor='#1e1e1e')
        ax = fig.add_subplot(111)
        ax.set_facecolor('#1e1e1e')

        if len(G.nodes()) <= 6:
            pos = nx.circular_layout(G)
        else:
            pos = nx.spring_layout(G, k=1.5, iterations=100, seed=42, scale=2)

        nx.draw_networkx_nodes(G, pos, node_color='#2196F3',
                               node_size=600, ax=ax)
        nx.draw_networkx_labels(G, pos, font_size=11,
                                font_weight='bold', font_color='white', ax=ax)

        if dirigido:
            aristas_normales = [(u, v) for u, v in G.edges() if u != v]
            lazos = [(u, v) for u, v in G.edges() if u == v]

            nx.draw_networkx_edges(G, pos, edgelist=aristas_normales,
                                   edge_color='#78909C',
                                   arrows=True, arrowsize=15,
                                   arrowstyle='->', ax=ax,
                                   connectionstyle='arc3,rad=0.1', width=1.5)

            nx.draw_networkx_edges(G, pos, edgelist=lazos,
                                   edge_color='#78909C',
                                   arrows=True, arrowsize=15,
                                   arrowstyle='->', ax=ax,
                                   connectionstyle='arc3,rad=0.5', width=1.5)
        else:
            aristas_normales = [(u, v) for u, v in G.edges() if u != v]
            lazos = [(u, v) for u, v in G.edges() if u == v]

            nx.draw_networkx_edges(G, pos, edgelist=aristas_normales,
                                   edge_color='#78909C',
                                   width=1.5, ax=ax)

            nx.draw_networkx_edges(G, pos, edgelist=lazos,
                                   edge_color='#78909C',
                                   connectionstyle='arc3,rad=0.5', width=1.5, ax=ax)

        edge_labels = nx.get_edge_attributes(G, 'weight')
        edge_labels = {k: f"{v:.0f}" if v == int(v) else f"{v:.1f}"
                       for k, v in edge_labels.items()}
        nx.draw_networkx_edge_labels(G, pos, edge_labels,
                                     font_size=9, font_color='#4CAF50',
                                     bbox=dict(boxstyle='round,pad=0.3',
                                               facecolor='#1e1e1e',
                                               edgecolor='none', alpha=0.7), ax=ax)

        tipo_grafo = "Dirigido" if dirigido else "No Dirigido"
        ax.set_title(f"Visualización del Grafo ({tipo_grafo})", fontsize=13,
                     fontweight='bold', color='white', pad=10)
        ax.axis('off')

        canvas = FigureCanvasTkAgg(fig, master=self.frame_grafo)
        canvas.draw()
        canvas.get_tk_widget().pack()

    def validar_kaufmann(self, matriz):
        """Validación básica para Kaufmann"""
        n = len(matriz)

        # Verificar que sea conexo
        if not Validador.es_conexo(matriz, n, False):
            return False, "❌ El grafo NO es CONEXO.\nKaufmann requiere un grafo conexo."

        return True, "✓ Grafo válido para Kaufmann"

    def validar_euleriano(self, matriz):
        """Valida requisitos para algoritmos eulerianos"""
        n = len(matriz)
        dirigido = self.es_dirigido.get()

        if not Validador.es_conexo(matriz, n, dirigido):
            return False, "❌ El grafo NO es CONEXO. Todos los vértices deben estar conectados."

        es_eul, mensaje = Validador.es_euleriano(matriz, n, dirigido)
        if not es_eul:
            return False, f"❌ {mensaje}"

        return True, f"✓ {mensaje}"

    def ejecutar_kaufmann(self):
        if self.modo_actual == "adyacencia":
            self.guardar_matriz_actual(self.matriz_adyacencia)
        else:
            self.guardar_matriz_actual(self.matriz_pesos)

        matriz = self.matriz_adyacencia
        etiquetas = self.obtener_etiquetas()

        valido, mensaje = self.validar_kaufmann(matriz)
        if not valido:
            messagebox.showwarning("Advertencia", mensaje + "\n\nEl algoritmo se ejecutará de todos modos.")

        AlgoritmoKaufmann.ejecutar(matriz, etiquetas, self.text_resultados)

    def ejecutar_fleury(self):
        if self.es_dirigido.get():
            messagebox.showerror("Error",
                                 "❌ Fleury solo funciona con grafos NO DIRIGIDOS.\n\nDesmarca 'Grafo Dirigido' y vuelve a intentar.")
            return

        if self.modo_actual == "adyacencia":
            self.guardar_matriz_actual(self.matriz_adyacencia)
        else:
            self.guardar_matriz_actual(self.matriz_pesos)

        matriz = self.matriz_adyacencia
        etiquetas = self.obtener_etiquetas()

        valido, mensaje = self.validar_euleriano(matriz)
        if not valido:
            messagebox.showerror("Error de Validación", mensaje)
            self.text_resultados.delete(1.0, tk.END)
            self.text_resultados.insert(tk.END, "=" * 60 + "\n")
            self.text_resultados.insert(tk.END, "VALIDACIÓN FALLIDA\n")
            self.text_resultados.insert(tk.END, "=" * 60 + "\n\n")
            self.text_resultados.insert(tk.END, mensaje + "\n")
            return

        AlgoritmoFleury.ejecutar(matriz, etiquetas, self.text_resultados)

    def ejecutar_hierholzer(self):
        if self.modo_actual == "adyacencia":
            self.guardar_matriz_actual(self.matriz_adyacencia)
        else:
            self.guardar_matriz_actual(self.matriz_pesos)

        matriz = self.matriz_adyacencia
        etiquetas = self.obtener_etiquetas()

        valido, mensaje = self.validar_euleriano(matriz)
        if not valido:
            messagebox.showwarning("Advertencia",
                                   mensaje + "\n\nEl algoritmo se ejecutará pero puede no encontrar solución.")

        AlgoritmoHierholzer.ejecutar(matriz, etiquetas, self.text_resultados)


# ==================== EJECUTAR ====================
if __name__ == "__main__":
    root = tk.Tk()
    app = InterfazGrafos(root)
    root.mainloop()